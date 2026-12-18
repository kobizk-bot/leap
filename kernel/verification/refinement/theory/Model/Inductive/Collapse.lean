module

public import Model.Inductive.Block
public import Metalean.Typing.Inversion
public import Metalean.Typing.Telescope
public import Metalean.Metatheory.Injectivity
public import Metalean.Metatheory.Unique

/-!
# Collapse, Per-Index Judgments, and Primary Stage Map

- `punitHead_block`: the seed head of any `P : Pred` has `PUnit.block`.
- Pure `PiApps`, `PiApps.teleFin`, `apps_typing_piApps`, `apps_substWF`, and `famAx_apps_inv`.
- `FormerEv` telescope-form congruence (`exp_to_tele`, `tele_to_exp`) and `expEnv_envWF` / `pubEnv_envWF`.
- `ordCtx`, **C1** (`collapseSubst_wf`), **C2** (`collapse_defeq`, `collapse_typeEq`, `collapse_teleWF`),
  and positional consequences (ordinary fields, recursive fields, target indices in `P.E`).
- **Instance 3 (primary)**: `primAxInst`, `primMap_defeq`, `primMap_typeEq`, `primMap_teleWF`.
-/

@[expose] public section

namespace Model

open Metalean Metalean.Checker.Value CategoryTheory
open Layered.Check (ctx_lam_wkClosed_apps_beta_R famIndTerm_noRec_typed)
open Leap.SessionTheory (FormerEv EntryEv ExitEv CtorEv PubCtorEv
  teleTake teleAt closedTele paramVars famAxConst
  famAxSigs famAxPrefix famAxHeadOf axEnv axEnvAux axEnvPrefix axEnvPrefix_sigs
  axEnv_envWF axEnvAux_get_base axEnvAux_get_fam sigsPrefix_eq)

/-! ### 1. `PUnit` seed block in any predecessor `P : Pred` -/

theorem punitBlock_map {ζ₁ ζ₂ : Sigs} (pre : ζ₁ ⟶ ζ₂) :
    (Metalean.Checker.Value.PUnit.block (ζ := ζ₁)).map pre =
      Metalean.Checker.Value.PUnit.block (ζ := ζ₂) := by
  dsimp [Inductive.map, Metalean.Checker.Value.PUnit.block]
  congr 1
  · funext s c
    refine Fin.cases ?_ (fun i => Fin.elim0 i) s
    refine Fin.cases ?_ (fun i => Fin.elim0 i) c
    dsimp [Ctor.map, Metalean.Checker.Value.PUnit.ctorDecl]
    congr <;> exact Subsingleton.elim _ _
  · funext a
    exact Fin.elim0 a

theorem punitHead_block (P : Pred) :
    (P.E.get (punitHead P)).block = Metalean.Checker.Value.PUnit.block := by
  unfold punitHead
  rw [Env.get_map P.pre .here, Entry.block_map]
  have h0 : (punitEnv.get .here).block = Metalean.Checker.Value.PUnit.block := by
    change ((Entry.inductive Metalean.Checker.Value.PUnit.block).map (.step .refl)).block = _
    rw [Entry.block_map]
    exact punitBlock_map (.step .refl)
  rw [h0]
  exact punitBlock_map P.pre.sigs

/-! ### 2. `teleTake` and `teleAt` helpers -/

private theorem tele_nil_unique {T : Nat → Type} {a : Nat} (Δ : Tele T a a) : Δ = .nil := by
  cases Δ with
  | nil => rfl
  | snoc Δ₀ _ =>
    have h := Δ₀.le
    omega

theorem teleTake_zero {ζ : Sigs} {ℓ a n : Nat} (Φ : Ctx ζ ℓ a (a + n)) :
    teleTake Φ 0 (Nat.zero_le n) = .nil :=
  tele_nil_unique _

private theorem teleCastEnd_snoc {T : Nat → Type} {a b b' : Nat} (h : b = b')
    (Δ : Tele T a b) (t : T b) :
    (Δ.snoc t).castEnd (congrArg Nat.succ h) = (Δ.castEnd h).snoc (h ▸ t) := by
  subst h; rfl

private theorem teleSplit_castEnd_snoc {T : Nat → Type} {a b : Nat} (h : a ≤ b)
    (k : Nat) {c : Nat} (Φ : Tele T a c) (t : T c)
    (hc : c = b + k) (hc1 : c + 1 = b + (k + 1)) :
    (Tele.split h (k + 1) ((Φ.snoc t).castEnd hc1)).1 =
      (Tele.split h k (Φ.castEnd hc)).1 := by
  have hce : (Φ.snoc t).castEnd hc1 = (Φ.castEnd hc).snoc (hc ▸ t) :=
    teleCastEnd_snoc hc Φ t
  rw [hce]
  rfl

private theorem teleSplit_castEnd_eq {T : Nat → Type} {a b : Nat} (h : a ≤ b)
    {k₁ k₂ c : Nat} (hk : k₁ = k₂) (Φ : Tele T a c)
    (h1 : c = b + k₁) (h2 : c = b + k₂) :
    (Tele.split h k₁ (Φ.castEnd h1)).1 = (Tele.split h k₂ (Φ.castEnd h2)).1 := by
  subst hk; rfl

/-- Appending a binder preserves every prefix of the original telescope. -/
theorem teleTake_snoc_le {ζ : Sigs} {ℓ a n : Nat} (Φ : Ctx ζ ℓ a (a + n))
    (t : Expr ζ ℓ (a + n)) (g : Nat) (hg : g ≤ n) :
    teleTake (Φ.snoc t) g (Nat.le_succ_of_le hg) = teleTake Φ g hg := by
  unfold teleTake
  rw [teleSplit_castEnd_eq (Nat.le_add_right a g) (show n + 1 - g = (n - g) + 1 by omega)
    (Φ.snoc t) (by omega) (by omega)]
  exact teleSplit_castEnd_snoc (Nat.le_add_right a g) (n - g) Φ t (by omega) (by omega)

theorem teleTake_full {ζ : Sigs} {ℓ a n : Nat} (Φ : Ctx ζ ℓ a (a + n)) :
    teleTake Φ n (Nat.le_refl n) = Φ := by
  unfold teleTake
  rw [teleSplit_castEnd_eq (Nat.le_add_right a n) (Nat.sub_self n) Φ (by omega) rfl]
  rfl

private theorem teleAt_of_take_eq {ζ : Sigs} {ℓ a n₁ n₂ : Nat}
    {Φ₁ : Ctx ζ ℓ a (a + n₁)} {Φ₂ : Ctx ζ ℓ a (a + n₂)} {g₁ : Fin n₁} {g₂ : Fin n₂}
    (hg : g₁.val = g₂.val)
    (ht : teleTake Φ₁ (g₁.val + 1) g₁.isLt =
      (congrArg (fun k => a + (k + 1)) hg.symm) ▸ teleTake Φ₂ (g₂.val + 1) g₂.isLt) :
    teleAt Φ₁ g₁ = (congrArg (fun k => a + k) hg.symm) ▸ teleAt Φ₂ g₂ := by
  cases g₁ with
  | mk m₁ h₁ =>
    cases g₂ with
    | mk m₂ h₂ =>
      dsimp only at hg
      subst hg
      dsimp only at ht ⊢
      unfold teleAt
      dsimp only
      rw [ht]
      cases teleTake Φ₂ (m₁ + 1) h₂
      rfl

theorem teleTake_succ {ζ : Sigs} {ℓ a n : Nat} (Φ : Ctx ζ ℓ a (a + n)) (g : Fin n) :
    teleTake Φ (g.val + 1) g.isLt = (teleTake Φ g.val g.isLt.le).snoc (teleAt Φ g) := by
  induction Φ using Tele.addInduction with
  | nil => exact Fin.elim0 g
  | snoc m Φ₀ t ih =>
    cases g using Fin.lastCases with
    | last =>
      have hfull : teleTake (Φ₀.snoc t) (m + 1) (Nat.le_refl _) = Φ₀.snoc t := teleTake_full _
      have hprev : teleTake (Φ₀.snoc t) m (Nat.le_succ m) = Φ₀ := by
        rw [teleTake_snoc_le Φ₀ t m (Nat.le_refl m), teleTake_full]
      have hat : teleAt (Φ₀.snoc t) (Fin.last m) = t := by
        unfold teleAt
        have : teleTake (Φ₀.snoc t) ((Fin.last m).val + 1) (Fin.last m).isLt = Φ₀.snoc t := hfull
        rw [this]
        rfl
      rw [hat]
      change teleTake (Φ₀.snoc t) (m + 1) (Nat.le_refl _) =
        (teleTake (Φ₀.snoc t) m (Nat.le_succ m)).snoc t
      rw [hfull, hprev]
    | cast g =>
      have h1 : teleTake (Φ₀.snoc t) (g.val + 1) (Nat.le_succ_of_le g.isLt) =
          teleTake Φ₀ (g.val + 1) g.isLt :=
        teleTake_snoc_le Φ₀ t (g.val + 1) g.isLt
      have h2 : teleTake (Φ₀.snoc t) g.val (Nat.le_succ_of_le g.isLt.le) =
          teleTake Φ₀ g.val g.isLt.le :=
        teleTake_snoc_le Φ₀ t g.val g.isLt.le
      have hat : teleAt (Φ₀.snoc t) g.castSucc = teleAt Φ₀ g :=
        teleAt_of_take_eq (g₁ := g.castSucc) (g₂ := g) rfl h1
      rw [hat]
      change teleTake (Φ₀.snoc t) (g.val + 1) (Nat.le_succ_of_le g.isLt) =
        (teleTake (Φ₀.snoc t) g.val (Nat.le_succ_of_le g.isLt.le)).snoc (teleAt Φ₀ g)
      rw [h1, h2]
      exact ih g

theorem teleTake_entry {ζ : Sigs} {ℓ a n : Nat} (Φ : Ctx ζ ℓ a (a + n)) (g : Fin n) :
    teleAt Φ g = Φ.entry (p := a + g.val) (by omega) (by omega) := by
  induction Φ using Tele.addInduction with
  | nil => exact Fin.elim0 g
  | snoc m Φ₀ t ih =>
    cases g using Fin.lastCases with
    | last =>
      have hat : teleAt (Φ₀.snoc t) (Fin.last m) = t := by
        unfold teleAt
        have hfull : teleTake (Φ₀.snoc t) ((Fin.last m).val + 1) (Fin.last m).isLt = Φ₀.snoc t :=
          teleTake_full _
        rw [hfull]
        rfl
      rw [hat]
      simp [Fin.val_last]
    | cast g =>
      have h1 : teleTake (Φ₀.snoc t) (g.val + 1) (Nat.le_succ_of_le g.isLt) =
          teleTake Φ₀ (g.val + 1) g.isLt :=
        teleTake_snoc_le Φ₀ t (g.val + 1) g.isLt
      have hat : teleAt (Φ₀.snoc t) g.castSucc = teleAt Φ₀ g :=
        teleAt_of_take_eq (g₁ := g.castSucc) (g₂ := g) rfl h1
      rw [hat, ih g]
      have hne : g.val ≠ m := Nat.ne_of_lt g.isLt
      simp [Fin.val_castSucc, Ctx.entry, hne]

/-! ### 3. Pure `PiApps`, `apps_typing_piApps`, `apps_substWF`, and `famAx_apps_inv` -/

/-- A type `H` applied step by step through Π types to the arguments `xs`, with result type `R`. -/
inductive PiApps {ζ : Sigs} {ℓ n : Nat} (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (H : Expr ζ ℓ n) :
    List (Expr ζ ℓ n) → Expr ζ ℓ n → Prop
  | nil : PiApps E Γ H List.nil H
  | snoc {xs : List (Expr ζ ℓ n)} {R D R' a : Expr ζ ℓ n} {B : Expr ζ ℓ (n + 1)} :
      PiApps E Γ H xs R → (E[Γ] ⊢ R ≡ .forallE D B typ) → (E[Γ] ⊢ a : D) →
      (E[Γ] ⊢ B.inst a ≡ R' typ) → PiApps E Γ H (xs ++ [a]) R'

theorem PiApps.nil_inv {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} {H R : Expr ζ ℓ n}
    (h : PiApps E Γ H List.nil R) : R = H := by
  generalize hl : (List.nil : List (Expr ζ ℓ n)) = l at h
  cases h with
  | nil => rfl
  | snoc => simp at hl

theorem PiApps.snoc_inv {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} {H R' x : Expr ζ ℓ n}
    {xs : List (Expr ζ ℓ n)} (h : PiApps E Γ H (xs ++ [x]) R') :
    ∃ (R D : Expr ζ ℓ n) (B : Expr ζ ℓ (n + 1)), PiApps E Γ H xs R ∧ (E[Γ] ⊢ R ≡ .forallE D B typ) ∧
      (E[Γ] ⊢ x : D) ∧ (E[Γ] ⊢ B.inst x ≡ R' typ) := by
  generalize hl : xs ++ [x] = l at h
  cases h with
  | nil => simp at hl
  | snoc hpa hR hx hB =>
    obtain ⟨rfl, h2⟩ := List.append_inj' hl rfl
    injection h2 with h3
    subst h3
    exact ⟨_, _, _, hpa, hR, hx, hB⟩

/-- `PiApps` over a telescope `X` with `k` binders, returning per-argument typings and result type. -/
theorem PiApps.teleFin {ζ : Sigs} {E : Env ζ} {ℓ n a : Nat} (hE : EnvWF E) {Γ : Ctx ζ ℓ 0 n}
    (hΓ : E[Γ] ⊢ ok) {H : Expr ζ ℓ n} (ps : Subst ζ ℓ a n) {k : Nat} (X : Ctx ζ ℓ a (a + k)) :
    ∀ (T : Expr ζ ℓ (a + k)) {xs : List (Expr ζ ℓ n)} {R : Expr ζ ℓ n},
      PiApps E Γ H xs R → xs.length = k → (E[Γ] ⊢ H ≡ (X.pi T).subst ps typ) →
      ∃ xsF : Fin k → Expr ζ ℓ n, (∀ (i : Fin k) (hi : i.val < xs.length), xsF i = xs[i.val]) ∧
        (∀ p : Fin k, E[Γ] ⊢ xsF p : (X.entry (p := a + p.val) (by omega) (by omega)).subst
          (Fin.append ps fun previous : Fin p.val => xsF (previous.castLE p.isLt.le))) ∧
        (E[Γ] ⊢ R ≡ T.subst (Fin.append ps xsF) typ) := by
  induction X using Tele.addInduction with
  | nil =>
    intro T xs R hpa hlen hH
    obtain rfl : xs = List.nil := List.eq_nil_of_length_eq_zero hlen
    rw [hpa.nil_inv]
    exact ⟨Fin.elim0, fun i => i.elim0, fun p => p.elim0, by simpa using hH⟩
  | snoc k X t ih =>
    intro T xs R hpa hlen hH
    have hne : xs ≠ List.nil := fun h => by subst h; simp at hlen
    obtain ⟨xs₀, x, rfl⟩ : ∃ xs₀ x, xs = xs₀ ++ [x] :=
      ⟨xs.dropLast, xs.getLast hne, (List.dropLast_append_getLast hne).symm⟩
    obtain ⟨R₀, D, B, hpa₀, hR₀, hx, hBR⟩ := hpa.snoc_inv
    obtain ⟨xsF₀, hxs₀, hty₀, hR₀σ⟩ := ih (.forallE t T) hpa₀ (by simpa using hlen) hH
    have hpi : E[Γ] ⊢ .forallE D B ≡ .forallE (t.subst (Fin.append ps xsF₀))
        (T.subst (Subst.lift (Fin.append ps xsF₀))) typ := hR₀.symm.trans hR₀σ
    obtain ⟨hDt, hBT⟩ := TypeEq.forallE_inj hE hΓ hpi
    have hx' : E[Γ] ⊢ x : t.subst (Fin.append ps xsF₀) := hDt.conv hx
    have hext : Subst.extend (Fin.append ps xsF₀) x = Fin.append ps (Fin.snoc xsF₀ x) := by
      simp [Subst.extend, ← Fin.append_snoc]
    refine ⟨Fin.snoc xsF₀ x, fun i hi => ?_, fun p => ?_, ?_⟩
    · cases i using Fin.lastCases with
      | last =>
        simp only [Fin.snoc_last, Fin.val_last]
        have hl : xs₀.length = k := by simpa using hlen
        rw [List.getElem_append_right (by omega)]
        simp [hl]
      | cast i =>
        simp only [Fin.snoc_castSucc, Fin.val_castSucc]
        have hl : xs₀.length = k := by simpa using hlen
        rw [List.getElem_append_left (by omega)]
        exact hxs₀ i (by omega)
    · cases p using Fin.lastCases with
      | last =>
        have hfun : (fun previous : Fin (Fin.last k).val =>
            (Fin.snoc xsF₀ x : Fin (k + 1) → Expr ζ ℓ n) (previous.castLE (Fin.last k).isLt.le)) = xsF₀ := by
          funext q
          have : q.castLE (Fin.last k).isLt.le = (q.castSucc : Fin (k + 1)) := Fin.ext rfl
          rw [this, Fin.snoc_castSucc]
        rw [hfun, Fin.snoc_last]
        simpa using hx'
      | cast p =>
        have hfun : (fun previous : Fin p.castSucc.val =>
            (Fin.snoc xsF₀ x : Fin (k + 1) → Expr ζ ℓ n) (previous.castLE p.castSucc.isLt.le)) =
            fun previous : Fin p.val => xsF₀ (previous.castLE p.isLt.le) := by
          funext q
          have : q.castLE p.castSucc.isLt.le = ((q.castLE p.isLt.le).castSucc : Fin (k + 1)) := Fin.ext rfl
          rw [this, Fin.snoc_castSucc]
        rw [hfun, Fin.snoc_castSucc]
        simpa using hty₀ p
    · have h1 := TypeEq.instCongr hΓ hx hBT
      rw [Expr.inst_subst_lift, hext] at h1
      exact hBR.symm.trans h1

/-- Typed spine application `f.apps xs : T` produces a `PiApps` derivation from some head type `Hf`. -/
theorem apps_typing_piApps {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} (hE : EnvWF E) {Γ : Ctx ζ ℓ 0 n}
    (hΓ : E[Γ] ⊢ ok) {f : Expr ζ ℓ n} :
    ∀ {k : Nat} (xs : Fin k → Expr ζ ℓ n) {T : Expr ζ ℓ n},
      (E[Γ] ⊢ f.apps xs : T) →
      ∃ Hf, (E[Γ] ⊢ f : Hf) ∧ PiApps E Γ Hf (List.ofFn xs) T
  | 0, _, T, h => ⟨T, by simpa [Expr.apps_zero] using h, .nil⟩
  | m + 1, xs, T, h => by
    rw [Expr.apps_last] at h
    obtain ⟨D, B, hf, hx, hTB⟩ := Defeq.app_inv h
    obtain ⟨Hf, hfTy, hpa⟩ := apps_typing_piApps hE hΓ (fun i : Fin m => xs i.castSucc) hf
    refine ⟨Hf, hfTy, ?_⟩
    rw [List.ofFn_succ', List.concat_eq_append]
    exact .snoc hpa (.single hf.regular) hx hTB.symm

/-- Typed spine application of a head typed at `((X.pi T).subst ps)` directly yields per-argument
typings and the result type conversion. -/
theorem apps_teleFin {ζ : Sigs} {E : Env ζ} {ℓ n a k : Nat} (hE : EnvWF E) {Γ : Ctx ζ ℓ 0 n}
    (hΓ : E[Γ] ⊢ ok) {f : Expr ζ ℓ n} {ps : Subst ζ ℓ a n} (X : Ctx ζ ℓ a (a + k))
    (T : Expr ζ ℓ (a + k)) (xs : Fin k → Expr ζ ℓ n) {R : Expr ζ ℓ n}
    (hf : E[Γ] ⊢ f : (X.pi T).subst ps)
    (happ : E[Γ] ⊢ f.apps xs : R) :
    (∀ p : Fin k, E[Γ] ⊢ xs p : (X.entry (p := a + p.val) (by omega) (by omega)).subst
      (Fin.append ps fun previous : Fin p.val => xs (previous.castLE p.isLt.le))) ∧
    (E[Γ] ⊢ R ≡ T.subst (Fin.append ps xs) typ) := by
  obtain ⟨Hf, hf', hpa⟩ := apps_typing_piApps hE hΓ xs happ
  have hH : E[Γ] ⊢ Hf ≡ (X.pi T).subst ps typ := Defeq.uniqTy hE hΓ hf' hf
  obtain ⟨xsF, hxsF, hty, hR⟩ := hpa.teleFin hE hΓ ps X T (by simp) hH
  have hfeq : xsF = xs := funext fun i => by
    have := hxsF i (by simp)
    simpa using this
  subst hfeq
  exact ⟨hty, hR⟩

/-- Typed spine application of a head typed at a closed telescope Π `(X.pi T).wkClosed` directly
yields `SubstWF E X Γ xs` and result type conversion `R ≡ T.subst xs`. -/
theorem apps_substWF {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} (hE : EnvWF E) {Γ : Ctx ζ ℓ 0 n}
    (hΓ : E[Γ] ⊢ ok) {f : Expr ζ ℓ n} :
    ∀ {k : Nat} (X : Ctx ζ ℓ 0 k) (T : Expr ζ ℓ k) (xs : Fin k → Expr ζ ℓ n) {R : Expr ζ ℓ n},
      (E[Γ] ⊢ f : (X.pi T).wkClosed) →
      (E[Γ] ⊢ f.apps xs : R) →
      (E[Γ] ⊢ xs ⊣ X) ∧ (E[Γ] ⊢ R ≡ T.subst xs typ)
  | 0, .nil, T, xs, R, hf, happ => by
    rw [Expr.apps_zero] at happ
    have huniq := Defeq.uniqTy hE hΓ happ hf
    refine ⟨fun v => v.elim0, ?_⟩
    simpa [Ctx.pi, Tele.foldr, Expr.subst_closed] using huniq
  | k + 1, .snoc X₀ t, T, xs, R, hf, happ => by
    rw [Expr.apps_last] at happ
    obtain ⟨D, B, hf₀, hx, hTB⟩ := Defeq.app_inv happ
    have ⟨hσ₀, hpi⟩ := apps_substWF hE hΓ X₀ (.forallE t T) (fun i : Fin k => xs i.castSucc) hf hf₀
    have hpi' : E[Γ] ⊢ .forallE D B ≡ .forallE (t.subst (fun i : Fin k => xs i.castSucc))
        (T.subst (Subst.lift (fun i : Fin k => xs i.castSucc))) typ := hpi
    obtain ⟨hDt, hBT⟩ := TypeEq.forallE_inj hE hΓ hpi'
    have hx' : E[Γ] ⊢ xs (Fin.last k) : t.subst (fun i : Fin k => xs i.castSucc) := hDt.conv hx
    have hσ : E[Γ] ⊢ Subst.extend (fun i : Fin k => xs i.castSucc) (xs (Fin.last k)) ⊣ X₀.snoc t :=
      SubstEqR.extend hx' hσ₀
    have hext : Subst.extend (fun i : Fin k => xs i.castSucc) (xs (Fin.last k)) = xs := by
      funext v
      cases v using Fin.lastCases with
      | last => simp [Subst.extend_last]
      | cast v => simp [Subst.extend_castSucc]
    rw [hext] at hσ
    refine ⟨hσ, ?_⟩
    have hinst := TypeEq.instCongr hΓ hx hBT
    rw [Expr.inst_subst_lift, hext] at hinst
    exact hTB.trans hinst

end Model

namespace Leap.SessionTheory

open Metalean

/-! ### 4. `FormerEv` telescope-form congruence and `CtorEv` prefix well-formedness -/

/-- Closed telescope form `(params ++ indices j).pi (.sort level)` of each former `j`. -/
def FormerEv.teleTypes {ζ₀ : Sigs} {E₀ : Env ζ₀} {ℓ₀ k : Nat} (fe : FormerEv E₀ ℓ₀ k) :
    Fin k → Expr ζ₀ ℓ₀ 0 :=
  fun j => (fe.params ++ fe.indices j).pi (.sort fe.level)

/-- The telescope-form family-axiom environment for `fe`. -/
abbrev FormerEv.teleEnv {ζ₀ : Sigs} {E₀ : Env ζ₀} {ℓ₀ k : Nat} (fe : FormerEv E₀ ℓ₀ k) :
    Env (famAxSigs ζ₀ ℓ₀ k) :=
  axEnv E₀ fe.teleTypes

theorem FormerEv.expEnv_envWF {ζ₀ : Sigs} {E₀ : Env ζ₀} {ℓ₀ p r : Nat}
    (hE₀ : EnvWF E₀) (fe : FormerEv E₀ ℓ₀ (p + r)) : EnvWF fe.expEnv :=
  axEnv_envWF hE₀ (fun j => ⟨fe.uA j, fe.A_typed j⟩)

theorem FormerEv.pubEnv_envWF {ζ₀ : Sigs} {E₀ : Env ζ₀} {ℓ₀ p r : Nat}
    (hE₀ : EnvWF E₀) (fe : FormerEv E₀ ℓ₀ (p + r)) : EnvWF fe.pubEnv :=
  axEnv_envWF hE₀ (fun s => ⟨fe.uA (Fin.castAdd r s), fe.A_typed (Fin.castAdd r s)⟩)

theorem FormerEv.teleEnv_envWF {ζ₀ : Sigs} {E₀ : Env ζ₀} {ℓ₀ k : Nat}
    (hE₀ : EnvWF E₀) (fe : FormerEv E₀ ℓ₀ k) : EnvWF fe.teleEnv :=
  axEnv_envWF hE₀ (fun j => ⟨fe.uA j, (fe.A_conv j).right⟩)

theorem FormerEv.exp_to_tele {ζ₀ : Sigs} {E₀ : Env ζ₀} {ℓ₀ p r : Nat}
    (fe : FormerEv E₀ ℓ₀ (p + r)) {ℓ n : Nat}
    {Γ : Ctx (famAxSigs ζ₀ ℓ₀ (p + r)) ℓ 0 n} {e₁ e₂ t : Expr (famAxSigs ζ₀ ℓ₀ (p + r)) ℓ n}
    (h : fe.expEnv[Γ] ⊢ e₁ ≡ e₂ : t) :
    fe.teleEnv[Γ] ⊢ e₁ ≡ e₂ : t :=
  Model.axEnv_congr fe.A_conv h

theorem FormerEv.tele_to_exp {ζ₀ : Sigs} {E₀ : Env ζ₀} {ℓ₀ p r : Nat}
    (fe : FormerEv E₀ ℓ₀ (p + r)) {ℓ n : Nat}
    {Γ : Ctx (famAxSigs ζ₀ ℓ₀ (p + r)) ℓ 0 n} {e₁ e₂ t : Expr (famAxSigs ζ₀ ℓ₀ (p + r)) ℓ n}
    (h : fe.teleEnv[Γ] ⊢ e₁ ≡ e₂ : t) :
    fe.expEnv[Γ] ⊢ e₁ ≡ e₂ : t :=
  Model.axEnv_congr (fun j => (fe.A_conv j).symm) h

theorem FormerEv.exp_to_tele_typeEq {ζ₀ : Sigs} {E₀ : Env ζ₀} {ℓ₀ p r : Nat}
    (fe : FormerEv E₀ ℓ₀ (p + r)) {ℓ n : Nat}
    {Γ : Ctx (famAxSigs ζ₀ ℓ₀ (p + r)) ℓ 0 n} {t₁ t₂ : Expr (famAxSigs ζ₀ ℓ₀ (p + r)) ℓ n}
    (h : fe.expEnv[Γ] ⊢ t₁ ≡ t₂ typ) :
    fe.teleEnv[Γ] ⊢ t₁ ≡ t₂ typ :=
  Model.axEnv_typeEq_congr fe.A_conv h

theorem FormerEv.exp_to_tele_teleWF {ζ₀ : Sigs} {E₀ : Env ζ₀} {ℓ₀ p r : Nat}
    (fe : FormerEv E₀ ℓ₀ (p + r)) {ℓ a b : Nat} {Q : Level ℓ → Prop}
    {Γ : Ctx (famAxSigs ζ₀ ℓ₀ (p + r)) ℓ 0 a} {Δ : Ctx (famAxSigs ζ₀ ℓ₀ (p + r)) ℓ a b}
    (h : TeleWF fe.expEnv Q Γ Δ) :
    TeleWF fe.teleEnv Q Γ Δ :=
  Model.axEnv_teleWF_congr fe.A_conv h

theorem FormerEv.tele_to_exp_teleWF {ζ₀ : Sigs} {E₀ : Env ζ₀} {ℓ₀ p r : Nat}
    (fe : FormerEv E₀ ℓ₀ (p + r)) {ℓ a b : Nat} {Q : Level ℓ → Prop}
    {Γ : Ctx (famAxSigs ζ₀ ℓ₀ (p + r)) ℓ 0 a} {Δ : Ctx (famAxSigs ζ₀ ℓ₀ (p + r)) ℓ a b}
    (h : TeleWF fe.teleEnv Q Γ Δ) :
    TeleWF fe.expEnv Q Γ Δ :=
  Model.axEnv_teleWF_congr (fun j => (fe.A_conv j).symm) h

theorem FormerEv.exp_to_tele_ctxWF {ζ₀ : Sigs} {E₀ : Env ζ₀} {ℓ₀ p r : Nat}
    (fe : FormerEv E₀ ℓ₀ (p + r)) {ℓ n : Nat}
    {Γ : Ctx (famAxSigs ζ₀ ℓ₀ (p + r)) ℓ 0 n} (h : fe.expEnv[Γ] ⊢ ok) :
    fe.teleEnv[Γ] ⊢ ok := by
  simpa using (fe.exp_to_tele_teleWF h.teleWF).appendCtxWF .nil

/-- Well-formedness of the expanded constructor's prefix context `fe.paramsUp (p + r) ++ teleTake ev.Φ m hm`. -/
theorem CtorEv.ctxWF_prefix {ζ₀ : Sigs} {E₀ : Env ζ₀} {ℓ₀ p r : Nat}
    {fe : FormerEv E₀ ℓ₀ (p + r)} {j : Fin (p + r)} (ev : CtorEv fe j) :
    ∀ (m : Nat) (hm : m ≤ ev.nf), fe.expEnv[fe.paramsUp (p + r) ++ teleTake ev.Φ m hm] ⊢ ok
  | 0, _ => by
    rw [Model.teleTake_zero]
    have hp : TeleWF E₀ (fun _ => True) .nil fe.params := fe.params_wf
    have hm := TeleWF.map (axEnvPrefix E₀ fe.A (p + r) (Nat.le_refl _)) hp
    rw [axEnvPrefix_sigs] at hm
    simpa [FormerEv.paramsUp] using hm.appendCtxWF .nil
  | m + 1, hm => by
    let g : Fin ev.nf := ⟨m, hm⟩
    have hprev := ev.ctxWF_prefix m (Nat.le_of_succ_le hm)
    have hts := Model.teleTake_succ ev.Φ g
    change teleTake ev.Φ (m + 1) hm = (teleTake ev.Φ m (Nat.le_of_succ_le hm)).snoc (teleAt ev.Φ g) at hts
    rw [hts, Tele.append_snoc]
    exact hprev.snoc ⟨ev.u g, (ev.ann_conv g).right⟩

/-- Exact value of `CtorEv.ordVal` when `ev.exit g = .ordinary O hconv`. -/
theorem CtorEv.ordVal_eq_of_exit {ζ₀ : Sigs} {E₀ : Env ζ₀} {ℓ₀ p r : Nat}
    {fe : FormerEv E₀ ℓ₀ (p + r)} {j : Fin (p + r)} (ev : CtorEv fe j)
    (f : Fin ev.ordFields.length) (g : Fin ev.nf) (hg : ev.ordFields[f] = g)
    (O : Expr (famAxSigs ζ₀ ℓ₀ (p + r)) ℓ₀ (fe.np + g.val))
    (hconv : fe.expEnv[fe.paramsUp (p + r) ++ teleTake ev.Φ g.val g.isLt.le] ⊢ ev.Φw g ≡ O : .sort (ev.u g))
    (hex : ev.exit g = .ordinary O hconv) :
    ev.ordVal f = (congrArg (fun x : Fin ev.nf => fe.np + x.val) hg.symm) ▸ O := by
  cases hg
  unfold CtorEv.ordVal CtorEv.ordValAux
  split
  · rename_i O' _ h'
    rw [hex] at h'
    cases h'
    rfl
  · rename_i _ _ _ _ _ _ h'
    rw [hex] at h'
    cases h'

end Leap.SessionTheory

namespace Model

open Metalean Metalean.Checker.Value CategoryTheory
open Layered.Check (ctx_lam_wkClosed_apps_beta_R famIndTerm_noRec_typed)
open Leap.SessionTheory (FormerEv EntryEv ExitEv CtorEv PubCtorEv
  teleTake teleAt closedTele paramVars famAxConst
  famAxSigs famAxPrefix famAxHeadOf axEnv axEnvAux axEnvPrefix axEnvPrefix_sigs
  axEnv_envWF axEnvAux_get_base axEnvAux_get_fam sigsPrefix_eq)

/-- **(`famAx_apps_inv`):** A typed application of a family axiom `t` to `Fin.append ps is`
in `fe.teleEnv` yields `SubstWF` against `(fe.params ++ fe.indices t).map (famAxPrefix ...)` and
type equality of the result with `.sort fe.level`. -/
theorem famAx_apps_inv {ζ₀ : Sigs} {E₀ : Env ζ₀} {ℓ₀ k n : Nat} (hE₀ : EnvWF E₀)
    (fe : FormerEv E₀ ℓ₀ k) {Γ : Ctx (famAxSigs ζ₀ ℓ₀ k) ℓ₀ 0 n} (hΓ : fe.teleEnv[Γ] ⊢ ok)
    (t : Fin k) (ps : Fin fe.np → Expr (famAxSigs ζ₀ ℓ₀ k) ℓ₀ n)
    (is : Fin (fe.nidx t) → Expr (famAxSigs ζ₀ ℓ₀ k) ℓ₀ n)
    {R : Expr (famAxSigs ζ₀ ℓ₀ k) ℓ₀ n}
    (happ : fe.teleEnv[Γ] ⊢ (famAxConst ζ₀ ℓ₀ k t).apps (Fin.append ps is) : R) :
    (fe.teleEnv[Γ] ⊢ Fin.append ps is ⊣ (fe.params ++ fe.indices t).map (famAxPrefix ζ₀ ℓ₀ k)) ∧
    (fe.teleEnv[Γ] ⊢ R ≡ .sort fe.level typ) := by
  have hE := fe.teleEnv_envWF hE₀
  have hct := axEnvAux_get_fam E₀ fe.teleTypes k (Nat.le_refl k) t
  have hAt : E₀[.nil] ⊢ fe.teleTypes t : .sort (fe.uA t) := (fe.A_conv t).right
  have hAtMap : fe.teleEnv[.nil] ⊢ (fe.teleTypes t).map (famAxPrefix ζ₀ ℓ₀ k) : .sort (fe.uA t) := by
    have hm := Defeq.map (axEnvPrefix E₀ fe.teleTypes k (Nat.le_refl k)) hAt
    rwa [axEnvPrefix_sigs] at hm
  have hAtWk : fe.teleEnv[Γ] ⊢ ((fe.teleTypes t).map (famAxPrefix ζ₀ ℓ₀ k)).wkClosed : .sort (fe.uA t) := by
    simpa [Expr.wkClosed] using Defeq.wkClosed (Γ := Γ) hAtMap
  have hconstTy : fe.teleEnv[Γ] ⊢ famAxConst ζ₀ ℓ₀ k t :
      (((fe.params ++ fe.indices t).map (famAxPrefix ζ₀ ℓ₀ k)).pi (.sort fe.level)).wkClosed := by
    have hc : fe.teleEnv[Γ] ⊢ .const (famAxHeadOf ζ₀ ℓ₀ k t) Level.param :
        Expr.wkClosed ((fe.teleEnv.get (famAxHeadOf ζ₀ ℓ₀ k t)).constType{Level.param}) :=
      Defeq.constDF (by rw [hct, Expr.instL_param]; exact hAtWk)
    rw [hct, Expr.instL_param] at hc
    rw [FormerEv.teleTypes, Ctx.map_pi] at hc
    exact hc
  have ⟨hσ, hR⟩ := apps_substWF hE hΓ ((fe.params ++ fe.indices t).map (famAxPrefix ζ₀ ℓ₀ k))
    (.sort fe.level) (Fin.append ps is) hconstTy happ
  exact ⟨hσ, by simpa using hR⟩

/-! ### 5. `ordCtx`, **C1** (`collapseSubst_wf`), **C2**, and Consequences -/

/-- Positional ordinary prefix context `Γ° m` in `P.E`: `fe.params` followed by `(O g)°` for
every ordinary field `g < m`, in written order. -/
def ordCtx (P : Pred) {ℓ₀ p r : Nat} {fe : FormerEv P.E ℓ₀ (p + r)} {j : Fin (p + r)}
    (ev : CtorEv fe j) :
    (m : Nat) → (hm : m ≤ ev.nf) → Ctx P.ζ ℓ₀ 0 (fe.np + (ev.ordBefore m).length)
  | 0, _ => fe.params.castEnd (by simp [CtorEv.ordBefore_zero])
  | m + 1, hm =>
    let g : Fin ev.nf := ⟨m, hm⟩
    let prev := ordCtx P ev m (Nat.le_of_succ_le hm)
    match h : ev.exit g with
    | .ordinary O _ =>
      have hlen : (ev.ordBefore (m + 1)).length = (ev.ordBefore m).length + 1 := by
        have hs := ev.ordBefore_succ g
        change (ev.ordBefore (m + 1)).length = (ev.ordBefore m).length + if ev.isRec g then 0 else 1 at hs
        rw [hs]; simp [CtorEv.isRec, h]
      (prev.snoc (collapseExpr P ev m (Nat.le_of_succ_le hm) O)).castEnd (by rw [hlen]; omega)
    | .recursive _ _ _ _ _ _ =>
      have hlen : (ev.ordBefore (m + 1)).length = (ev.ordBefore m).length := by
        have hs := ev.ordBefore_succ g
        change (ev.ordBefore (m + 1)).length = (ev.ordBefore m).length + if ev.isRec g then 0 else 1 at hs
        rw [hs]; simp [CtorEv.isRec, h]
      prev.castEnd (by rw [hlen])

/-- Cast helper for `CtxWF` along `Tele.castEnd`. -/
private theorem ctxWF_castEnd {ζ : Sigs} {E : Env ζ} {ℓ n n' : Nat} (h : n = n')
    {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) : E[Γ.castEnd h] ⊢ ok := by
  subst h; exact hΓ

/-- Cast helper for `SubstWF` along `Tele.castEnd` on the target context. -/
private theorem substWF_castEnd_right {ζ : Sigs} {E : Env ζ} {ℓ a b b' : Nat} (h : b = b')
    {Γ₁ : Ctx ζ ℓ 0 a} {Γ₂ : Ctx ζ ℓ 0 b} {σ : Subst ζ ℓ a b}
    (hσ : E[Γ₂] ⊢ σ ⊣ Γ₁) :
    E[Γ₂.castEnd h] ⊢ (fun v => (σ v).rename (Fin.cast h)) ⊣ Γ₁ := by
  subst h
  have hfun : (fun v => (σ v).rename (Fin.cast rfl)) = σ := by
    funext v; exact Expr.rename_id _
  rwa [hfun]

/-- Weaken a `SubstWF` across one extra binder in the target context. -/
private theorem substWF_wk_right {ζ : Sigs} {E : Env ζ} {ℓ a b : Nat}
    {Γ₁ : Ctx ζ ℓ 0 a} {Γ₂ : Ctx ζ ℓ 0 b} {A : Expr ζ ℓ b} {σ : Subst ζ ℓ a b}
    (hσ : E[Γ₂] ⊢ σ ⊣ Γ₁) :
    E[Γ₂.snoc A] ⊢ (fun v => (σ v).wk) ⊣ Γ₁ := by
  intro v
  have hv := (hσ v).wk A
  have hsub : ((Γ₁.get v).subst σ).wk = (Γ₁.get v).subst (fun w => (σ w).wk) := by
    simp only [Expr.wk, Expr.wkFrom, Expr.subst_rename]
    rfl
  rwa [← hsub]

/-- Collapse instance `AxInst` for `FormerEv P.E ℓ₀ k` into `P.E`. -/
def formerCollapseInst (P : Pred) {ℓ₀ k : Nat} (fe : FormerEv P.E ℓ₀ k) :
    AxInst P.E fe.teleTypes P.E Env.Prefix.refl .all :=
  axInstCollapse (punitHead P) (punitHead_block P) fe.params_wf fe.indices_wf

theorem formerCollapseInst_term (P : Pred) {ℓ₀ k : Nat} (fe : FormerEv P.E ℓ₀ k) :
    (formerCollapseInst P fe).term = collapseTerm P fe := rfl

theorem pi_body_sort {ζ : Sigs} {E : Env ζ} {ℓ a : Nat} {Γ : Ctx ζ ℓ 0 a} :
    ∀ {b : Nat} {Δ : Ctx ζ ℓ a b} {B : Expr ζ ℓ b} {u : Level ℓ},
      (E[Γ] ⊢ Δ.pi B : .sort u) → E[Γ ++ Δ] ⊢ B typ
  | _, .nil, B, u, h => ⟨u, h⟩
  | _, .snoc Δ₀ A, B, u, h => by
    have ⟨u', hpi⟩ := pi_body_sort (Δ := Δ₀) (B := .forallE A B) h
    exact (Defeq.forallE_inv hpi).2

/-- `classifyFamAxHead` on `famAxHeadOf` returns `.fam j`. -/
theorem classifyFamAxHead_fam {ζ₀ : Sigs} {ℓ₀ : Nat} :
    ∀ (k : Nat) (j : Fin k),
      Leap.SessionTheory.classifyFamAxHead ζ₀ ℓ₀ k (famAxHeadOf ζ₀ ℓ₀ k j) = .fam j
  | 0, j => j.elim0
  | k + 1, j => by
    cases j using Fin.lastCases with
    | last =>
      have hhead : famAxHeadOf ζ₀ ℓ₀ (k + 1) (Fin.last k) = .here := by
        unfold famAxHeadOf; simp only [Fin.val_last, ↓reduceDIte]; rfl
      have haux : ∀ (η : Head (famAxSigs ζ₀ ℓ₀ (k + 1)) (.const .axiom ℓ₀))
          (hη : η = .here),
          Leap.SessionTheory.classifyFamAxHead ζ₀ ℓ₀ (k + 1) η =
            (hη.trans hhead.symm) ▸ .fam (Fin.last k) := by
        intro η hη; subst hη
        rfl
      exact haux _ hhead
    | cast j =>
      have hhead : famAxHeadOf ζ₀ ℓ₀ (k + 1) j.castSucc = .there (famAxHeadOf ζ₀ ℓ₀ k j) := by
        conv_lhs => unfold famAxHeadOf
        simp only [Fin.val_castSucc, j.isLt.ne, ↓reduceDIte]
        rfl
      have haux : ∀ (η : Head (famAxSigs ζ₀ ℓ₀ (k + 1)) (.const .axiom ℓ₀))
          (hη : η = .there (famAxHeadOf ζ₀ ℓ₀ k j)),
          Leap.SessionTheory.classifyFamAxHead ζ₀ ℓ₀ (k + 1) η =
            (hη.trans hhead.symm) ▸ .fam j.castSucc := by
        intro η hη; subst hη
        simp only [Leap.SessionTheory.classifyFamAxHead, classifyFamAxHead_fam k j]
        rfl
      exact haux _ hhead

theorem axMap_const_fam {ζ₀ ζ₁ : Sigs} {ℓ₀ k ℓ n : Nat} (pre : ζ₀ ⟶ ζ₁)
    (target : Fin k → {ℓ' : Nat} → (Fin ℓ₀ → Level ℓ') → Expr ζ₁ ℓ' 0)
    (j : Fin k) (ls : Fin ℓ₀ → Level ℓ) :
    axMap pre target (.const (famAxHeadOf ζ₀ ℓ₀ k j) ls : Expr (famAxSigs ζ₀ ℓ₀ k) ℓ n) =
      (target j ls).wkClosed := by
  rw [axMap_const, classifyFamAxHead_fam]
  rfl

/-- Substitute a `TeleWFR` along a typed substitution `hσ`. -/
theorem teleWFR_substN {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ} {ℓ a b : Nat}
    {P : Level ℓ → Prop} {Γ₁ : Ctx ζ ℓ 0 a} {Γ₂ : Ctx ζ ℓ 0 b} {σ : Subst ζ ℓ a b}
    (hσ : E[Γ₂] ⊢[K] σ ⊣ Γ₁) {k : Nat} {Δ : Ctx ζ ℓ a (a + k)}
    (hΔ : TeleWFR E K P Γ₁ Δ) : TeleWFR E K P Γ₂ (Ctx.substN σ k Δ) := by
  induction Δ using Tele.addInduction with
  | nil => exact .nil
  | snoc k Δ₀ t ih =>
    cases hΔ with
    | snoc hΔ₀ ht =>
      obtain ⟨u, hPu, ht⟩ := ht
      refine .snoc (ih hΔ₀) ⟨u, hPu, ?_⟩
      have hlift : E[Γ₂ ++ Ctx.substN σ k Δ₀] ⊢[K] σ.liftN k ⊣ Γ₁ ++ Δ₀ :=
        SubstEqR.liftN hΔ₀ hσ
      exact ht.substitution hlift

private theorem collapseSubst_succ_ordinary (P : Pred) {ℓ₀ p r : Nat}
    {fe : FormerEv P.E ℓ₀ (p + r)} {j : Fin (p + r)} (ev : CtorEv fe j)
    (m : Nat) (hm : m + 1 ≤ ev.nf)
    (O : Expr (famAxSigs P.ζ ℓ₀ (p + r)) ℓ₀ (fe.np + m))
    (hconv : fe.expEnv[fe.paramsUp (p + r) ++ teleTake ev.Φ m (Nat.le_of_succ_le hm)] ⊢
      ev.Φw ⟨m, hm⟩ ≡ O : .sort (ev.u ⟨m, hm⟩))
    (hExit : ev.exit ⟨m, hm⟩ = .ordinary O hconv)
    (hle : fe.np + (ev.ordBefore m).length ≤ fe.np + (ev.ordBefore (m + 1)).length)
    (hlt_last : fe.np + (ev.ordBefore m).length < fe.np + (ev.ordBefore (m + 1)).length) :
    collapseSubst P ev (m + 1) hm = fun v : Var (fe.np + (m + 1)) =>
      if hv : v.val < fe.np + m then
        (collapseSubst P ev m (Nat.le_of_succ_le hm) ⟨v.val, hv⟩).rename (Fin.castLE hle)
      else
        .var ⟨fe.np + (ev.ordBefore m).length, hlt_last⟩ := by
  dsimp only [collapseSubst]
  split
  · rfl
  · rename_i _ _ _ _ _ _ h'
    rw [hExit] at h'
    cases h'

private theorem collapseSubst_succ_recursive (P : Pred) {ℓ₀ p r : Nat}
    {fe : FormerEv P.E ℓ₀ (p + r)} {j : Fin (p + r)} (ev : CtorEv fe j)
    (m : Nat) (hm : m + 1 ≤ ev.nf)
    (arity : Nat)
    (Δ : Ctx (famAxSigs P.ζ ℓ₀ (p + r)) ℓ₀ (fe.np + m) (fe.np + m + arity))
    (t : Fin (p + r))
    (κ : Fin (fe.nidx t) → Expr (famAxSigs P.ζ ℓ₀ (p + r)) ℓ₀ (fe.np + m + arity))
    (hΔ : TeleWF fe.expEnv (fun _ => True) (fe.paramsUp (p + r) ++ teleTake ev.Φ m (Nat.le_of_succ_le hm)) Δ)
    (hconv : fe.expEnv[fe.paramsUp (p + r) ++ teleTake ev.Φ m (Nat.le_of_succ_le hm)] ⊢
      ev.Φw ⟨m, hm⟩ ≡ Δ.pi ((famAxConst P.ζ ℓ₀ (p + r) t).apps (Fin.append (paramVars fe.np (by omega)) κ)) :
      .sort (ev.u ⟨m, hm⟩))
    (hExit : ev.exit ⟨m, hm⟩ = .recursive arity Δ t κ hΔ hconv)
    (hEq : fe.np + (ev.ordBefore m).length = fe.np + (ev.ordBefore (m + 1)).length) :
    collapseSubst P ev (m + 1) hm = fun v : Var (fe.np + (m + 1)) =>
      let prev := collapseSubst P ev m (Nat.le_of_succ_le hm)
      let Δ' := Ctx.substN prev arity (axMapCtx Sigs.Prefix.refl (collapseTerm P fe) Δ)
      if hv : v.val < fe.np + m then
        (prev ⟨v.val, hv⟩).rename (Fin.cast hEq)
      else
        (Δ'.lam (Metalean.Checker.Value.PUnit.unit (punitHead P) fe.level)).rename (Fin.cast hEq) := by
  dsimp only [collapseSubst]
  split
  · rename_i _ _ h'
    rw [hExit] at h'
    cases h'
  · rename_i _ _ _ _ _ _ h'
    rw [hExit] at h'
    cases h'
    rfl

/-- **C1 (`collapseSubst_wf`):** Simultaneously proves `P.E[ordCtx P ev m hm] ⊢ ok` and
`P.E[ordCtx P ev m hm] ⊢ collapseSubst P ev m hm ⊣ axMapCtx .refl (collapseTerm P fe) (fe.paramsUp (p + r) ++ teleTake ev.Φ m hm)`. -/
theorem collapseSubst_wf (P : Pred) {ℓ₀ p r : Nat} {fe : FormerEv P.E ℓ₀ (p + r)} {j : Fin (p + r)}
    (ev : CtorEv fe j) :
    ∀ (m : Nat) (hm : m ≤ ev.nf),
      (P.E[ordCtx P ev m hm] ⊢ ok) ∧
      (P.E[ordCtx P ev m hm] ⊢ collapseSubst P ev m hm ⊣
        axMapCtx Sigs.Prefix.refl (collapseTerm P fe) (fe.paramsUp (p + r) ++ teleTake ev.Φ m hm))
  | 0, _ => by
    have h0 : fe.np + (ev.ordBefore 0).length = fe.np := by simp [CtorEv.ordBefore_zero]
    have hΓ₀ : P.E[fe.params] ⊢ ok := by simpa using fe.params_wf.appendCtxWF .nil
    have hctx : axMapCtx Sigs.Prefix.refl (collapseTerm P fe) (fe.paramsUp (p + r) ++ teleTake ev.Φ 0 (Nat.zero_le _)) =
        fe.params := by
      rw [teleTake_zero, Tele.append_nil, FormerEv.paramsUp, axMapCtx_of_prefix]
      exact (Ctx.functor ℓ₀ 0 fe.np).map_id_apply P.ζ fe.params
    refine ⟨ctxWF_castEnd h0.symm hΓ₀, ?_⟩
    rw [hctx]
    have hid : P.E[fe.params] ⊢ Subst.id ⊣ fe.params := SubstWF.id hΓ₀
    have hcast := substWF_castEnd_right h0.symm hid
    simpa [collapseSubst, ordCtx, Subst.id] using hcast
  | m + 1, hm => by
    let g : Fin ev.nf := ⟨m, hm⟩
    let prev := collapseSubst P ev m (Nat.le_of_succ_le hm)
    let Γm := ordCtx P ev m (Nat.le_of_succ_le hm)
    let Γ_exp := fe.paramsUp (p + r) ++ teleTake ev.Φ m (Nat.le_of_succ_le hm)
    have ⟨hΓm, hσm⟩ := collapseSubst_wf P ev m (Nat.le_of_succ_le hm)
    -- C2 at `m`: any `fe.expEnv` derivation in `Γ_exp` collapses into `P.E[Γm]`
    have hC2 : ∀ {e₁ e₂ t}, fe.expEnv[Γ_exp] ⊢ e₁ ≡ e₂ : t →
        P.E[Γm] ⊢ collapseExpr P ev m (Nat.le_of_succ_le hm) e₁ ≡
          collapseExpr P ev m (Nat.le_of_succ_le hm) e₂ :
          collapseExpr P ev m (Nat.le_of_succ_le hm) t := fun h => by
      have h1 := axInst_sound (formerCollapseInst P fe) (fe.exp_to_tele h)
      exact h1.substitution hσm
    have hΓ_src : axMapCtx Sigs.Prefix.refl (collapseTerm P fe)
        (fe.paramsUp (p + r) ++ teleTake ev.Φ (m + 1) hm) =
        (axMapCtx Sigs.Prefix.refl (collapseTerm P fe) Γ_exp).snoc
          (axMap Sigs.Prefix.refl (collapseTerm P fe) (teleAt ev.Φ g)) := by
      have hts := teleTake_succ ev.Φ g
      change teleTake ev.Φ (m + 1) hm = (teleTake ev.Φ m (Nat.le_of_succ_le hm)).snoc (teleAt ev.Φ g) at hts
      rw [hts, Tele.append_snoc]
      rfl
    rw [hΓ_src]
    have hann := hC2 (ev.ann_conv g)
    unfold ordCtx collapseSubst
    dsimp only
    split
    · -- Ordinary exit
      rename_i O hconv hExit
      have hlen : (ev.ordBefore (m + 1)).length = (ev.ordBefore m).length + 1 := by
        have hs := ev.ordBefore_succ g
        change (ev.ordBefore (m + 1)).length = (ev.ordBefore m).length + if ev.isRec g then 0 else 1 at hs
        rw [hs]; simp [CtorEv.isRec, g, hExit]
      have hOeq : P.E[Γm] ⊢ collapseExpr P ev m (Nat.le_of_succ_le hm) O ≡
          collapseExpr P ev m (Nat.le_of_succ_le hm) (teleAt ev.Φ g) : .sort (ev.u g) :=
        (hC2 hconv).symm.trans hann
      have hΓ' : P.E[Γm.snoc (collapseExpr P ev m (Nat.le_of_succ_le hm) O)] ⊢ ok :=
        hΓm.snoc ⟨ev.u g, hOeq.left⟩
      refine ⟨ctxWF_castEnd (by rw [hlen]; omega) hΓ', ?_⟩
      have hσwk : P.E[Γm.snoc (collapseExpr P ev m (Nat.le_of_succ_le hm) O)] ⊢
          (fun v => (prev v).wk) ⊣ axMapCtx Sigs.Prefix.refl (collapseTerm P fe) Γ_exp :=
        substWF_wk_right hσm
      have hvar : P.E[Γm.snoc (collapseExpr P ev m (Nat.le_of_succ_le hm) O)] ⊢
          Expr.var (Fin.last _) :
          (collapseExpr P ev m (Nat.le_of_succ_le hm) (teleAt ev.Φ g)).wk := by
        have hv : P.E[Γm.snoc (collapseExpr P ev m (Nat.le_of_succ_le hm) O)] ⊢
            Expr.var (Fin.last _) :
            (collapseExpr P ev m (Nat.le_of_succ_le hm) O).wk := by
          have hget : P.E[Γm.snoc (collapseExpr P ev m (Nat.le_of_succ_le hm) O)] ⊢
              (Γm.snoc (collapseExpr P ev m (Nat.le_of_succ_le hm) O)).get (Fin.last _) : .sort (ev.u g) := by
            rw [Ctx.get_last]
            exact hOeq.left.wk (collapseExpr P ev m (Nat.le_of_succ_le hm) O)
          simpa [Ctx.get_last] using Defeq.var hget
        exact Defeq.defeqDF (hOeq.wk (collapseExpr P ev m (Nat.le_of_succ_le hm) O)) hv
      have hsubEq : (axMap Sigs.Prefix.refl (collapseTerm P fe) (teleAt ev.Φ g)).subst (fun v => (prev v).wk) =
          (collapseExpr P ev m (Nat.le_of_succ_le hm) (teleAt ev.Φ g)).wk := by
        unfold collapseExpr
        simp only [Expr.wk, Expr.wkFrom, Expr.subst_rename]
        rfl
      have hσext : P.E[Γm.snoc (collapseExpr P ev m (Nat.le_of_succ_le hm) O)] ⊢
          Subst.extend (fun v => (prev v).wk) (.var (Fin.last _)) ⊣
            (axMapCtx Sigs.Prefix.refl (collapseTerm P fe) Γ_exp).snoc
              (axMap Sigs.Prefix.refl (collapseTerm P fe) (teleAt ev.Φ g)) :=
        SubstEqR.extend (by rwa [hsubEq]) hσwk
      let hEq : fe.np + (ev.ordBefore m).length + 1 = fe.np + (ev.ordBefore (m + 1)).length := by
        rw [hlen]; omega
      let hle : fe.np + (ev.ordBefore m).length ≤ fe.np + (ev.ordBefore (m + 1)).length := by
        rw [hlen]; omega
      let hlt_last : fe.np + (ev.ordBefore m).length < fe.np + (ev.ordBefore (m + 1)).length := by
        rw [hlen]; omega
      have hcast := substWF_castEnd_right hEq hσext
      have hfun : (fun v => (Subst.extend (fun w => (prev w).wk) (.var (Fin.last _)) v).rename
            (Fin.cast hEq)) =
          fun v : Var (fe.np + (m + 1)) =>
            if hv : v.val < fe.np + m then
              (prev ⟨v.val, hv⟩).rename (Fin.castLE hle)
            else
              .var ⟨fe.np + (ev.ordBefore m).length, hlt_last⟩ := by
        funext v
        cases v using Fin.lastCases with
        | last =>
          have hnot : ¬ ((Fin.last (fe.np + m)).val < fe.np + m) := by simp
          simp only [Subst.extend_last, hnot, ↓reduceDIte]
          rfl
        | cast v =>
          have hlt : v.castSucc.val < fe.np + m := v.isLt
          simp only [Subst.extend_castSucc, hlt, ↓reduceDIte, Expr.wk, Expr.wkFrom, Expr.rename_rename]
          congr 1; funext w; apply Fin.ext; simp [Ren.comp, Ren.wkFrom]
      rw [hfun] at hcast
      change P.E[_] ⊢ collapseSubst P ev (m + 1) hm ⊣ _
      rw [collapseSubst_succ_ordinary P ev m hm O hconv hExit hle hlt_last]
      exact hcast
    · -- Recursive exit
      rename_i arity Δ t κ hΔ hconv hExit
      have hlen : (ev.ordBefore (m + 1)).length = (ev.ordBefore m).length := by
        have hs := ev.ordBefore_succ g
        change (ev.ordBefore (m + 1)).length = (ev.ordBefore m).length + if ev.isRec g then 0 else 1 at hs
        rw [hs]; simp [CtorEv.isRec, g, hExit]
      refine ⟨ctxWF_castEnd (by rw [hlen]) hΓm, ?_⟩
      -- 1. Collapse the argument telescope Δ to Δ'
      let Δ' : Ctx P.ζ ℓ₀ (fe.np + (ev.ordBefore m).length) (fe.np + (ev.ordBefore m).length + arity) :=
        Ctx.substN prev arity (axMapCtx Sigs.Prefix.refl (collapseTerm P fe) Δ)
      have hΔ_src : TeleWF P.E (fun _ => True)
          (axMapCtx Sigs.Prefix.refl (collapseTerm P fe) Γ_exp)
          (axMapCtx Sigs.Prefix.refl (collapseTerm P fe) Δ) :=
        axInst_teleWF (formerCollapseInst P fe) (fe.exp_to_tele_teleWF hΔ)
      have hΔ_tele : TeleWF P.E (fun _ => True) Γm Δ' :=
        teleWFR_substN hσm hΔ_src
      -- 2. Type `Δ'.lam (PUnit.unit ...)` at `Δ'.pi (PUnit.type ...)` in `P.E[Γm]`
      have hUnitLam : P.E[Γm] ⊢ Δ'.lam (Metalean.Checker.Value.PUnit.unit (punitHead P) fe.level) :
          Δ'.pi (Metalean.Checker.Value.PUnit.type (punitHead P) fe.level) :=
        ctx_lam_typed_R hΔ_tele (Metalean.Checker.Value.PUnit.type_typed (punitHead_block P) fe.level)
          (Metalean.Checker.Value.PUnit.unit_typed (punitHead_block P) fe.level)
      -- 3. Extract per-index SubstWF for `(famAxConst ... t).apps (Fin.append (paramVars ...) κ)` in `fe.teleEnv[Γ_exp ++ Δ]`
      have hΓexp_wf : fe.teleEnv[Γ_exp] ⊢ ok := fe.exp_to_tele_ctxWF (ev.ctxWF_prefix m (Nat.le_of_succ_le hm))
      have hΓexpΔ_wf : fe.teleEnv[Γ_exp ++ Δ] ⊢ ok := (fe.exp_to_tele_teleWF hΔ).appendCtxWF hΓexp_wf
      have ⟨uBody, hBody⟩ := pi_body_sort (fe.exp_to_tele hconv.right)
      have ⟨hArgs_exp, _⟩ := famAx_apps_inv P.wf fe hΓexpΔ_wf t (paramVars fe.np (by omega)) κ hBody
      -- 4. Map `hArgs_exp` by `formerCollapseInst` and substitute by `prev.liftN arity`
      have hσ_lift : P.E[Γm ++ Δ'] ⊢ prev.liftN arity ⊣
          axMapCtx Sigs.Prefix.refl (collapseTerm P fe) (Γ_exp ++ Δ) := by
        rw [axMapCtx_append]
        exact SubstEqR.liftN hΔ_src hσm
      have hArgs_col : P.E[Γm ++ Δ'] ⊢
          (fun w => (axMap Sigs.Prefix.refl (collapseTerm P fe)
            (Fin.append (paramVars fe.np (by omega)) κ w)).subst (prev.liftN arity)) ⊣
          (fe.params ++ fe.indices t) := by
        intro w
        have hw := axInst_sound (formerCollapseInst P fe) (hArgs_exp w)
        have hw' := hw.substitution hσ_lift
        change P.E[Γm ++ Δ'] ⊢
          (axMap Sigs.Prefix.refl (collapseTerm P fe) (Fin.append (paramVars fe.np (by omega)) κ w)).subst (prev.liftN arity) :
          (axMap Sigs.Prefix.refl (collapseTerm P fe)
            ((((fe.params ++ fe.indices t).map (famAxPrefix P.ζ ℓ₀ (p + r))).get w).subst
              (Fin.append (paramVars fe.np (by omega)) κ))).subst (prev.liftN arity) at hw'
        have hctx_get : axMap Sigs.Prefix.refl (collapseTerm P fe)
            (((fe.params ++ fe.indices t).map (famAxPrefix P.ζ ℓ₀ (p + r))).get w) =
            (fe.params ++ fe.indices t).get w := by
          rw [Ctx.get_map, axMap_of_prefix]
          exact (Expr.functor ℓ₀ _).map_id_apply P.ζ _
        rw [← axMap_subst, hctx_get] at hw'
        simpa [Expr.subst_subst] using hw'
      -- 5. β-reduce `((collapseTerm P fe t Level.param).wkClosed).apps args` to `PUnit.type ...`
      have harg_wf : TeleWF P.E (fun _ => True) .nil (fe.params ++ fe.indices t) :=
        fe.params_wf.append (by simpa using fe.indices_wf t)
      have hbeta : P.E[Γm ++ Δ'] ⊢
          ((collapseTerm P fe t Level.param).wkClosed).apps
            (fun w => (axMap Sigs.Prefix.refl (collapseTerm P fe)
              (Fin.append (paramVars fe.np (by omega)) κ w)).subst (prev.liftN arity)) ≡
          Metalean.Checker.Value.PUnit.type (punitHead P) fe.level : .sort fe.level := by
        have hb := ctx_lam_wkClosed_apps_beta_R
          (E := P.E) (K := .all) (Γ := Γm ++ Δ')
          (Δ := fe.params ++ fe.indices t)
          (body := Metalean.Checker.Value.PUnit.type (punitHead P) fe.level)
          (ret := .sort fe.level)
          (xs := fun w => (axMap Sigs.Prefix.refl (collapseTerm P fe)
            (Fin.append (paramVars fe.np (by omega)) κ w)).subst (prev.liftN arity))
          harg_wf .sortDF (Metalean.Checker.Value.PUnit.type_typed (punitHead_block P) fe.level) hArgs_col
        simpa [collapseTerm, Ctx.instL_param, Level.inst_id,
          Metalean.Checker.Value.PUnit.type_subst] using hb
      -- 6. Lift β-reduction under `Δ'.pi` and compose with C2 of `hconv.symm.trans (ev.ann_conv g)`
      have hpiEq : TypeEqR P.E .all Γm
          (Δ'.pi (Metalean.Checker.Value.PUnit.type (punitHead P) fe.level))
          (collapseExpr P ev m (Nat.le_of_succ_le hm) (teleAt ev.Φ g)) := by
        have h1 : TypeEqR P.E .all Γm
            (Δ'.pi (Metalean.Checker.Value.PUnit.type (punitHead P) fe.level))
            (Δ'.pi (((collapseTerm P fe t Level.param).wkClosed).apps
              (fun w => (axMap Sigs.Prefix.refl (collapseTerm P fe)
                (Fin.append (paramVars fe.np (by omega)) κ w)).subst (prev.liftN arity)))) :=
          typeEqR_pi_body hΔ_tele (.single ⟨fe.level, hbeta.symm⟩)
        have h2 : P.E[Γm] ⊢
            collapseExpr P ev m (Nat.le_of_succ_le hm)
              (Δ.pi ((famAxConst P.ζ ℓ₀ (p + r) t).apps (Fin.append (paramVars fe.np (by omega)) κ))) ≡
            collapseExpr P ev m (Nat.le_of_succ_le hm) (teleAt ev.Φ g) : .sort (ev.u g) :=
          (hC2 hconv).symm.trans hann
        have hshape : collapseExpr P ev m (Nat.le_of_succ_le hm)
            (Δ.pi ((famAxConst P.ζ ℓ₀ (p + r) t).apps (Fin.append (paramVars fe.np (by omega)) κ))) =
            Δ'.pi (((collapseTerm P fe t Level.param).wkClosed).apps
              (fun w => (axMap Sigs.Prefix.refl (collapseTerm P fe)
                (Fin.append (paramVars fe.np (by omega)) κ w)).subst (prev.liftN arity))) := by
          unfold collapseExpr
          rw [axMap_pi, Ctx.pi_subst]
          congr 1
          rw [axMap_apps, Expr.subst_apps]
          congr 1
          · unfold famAxConst
            rw [axMap_const_fam, Expr.wkClosed_subst]
        rw [hshape] at h2
        exact typeEqR_trans h1 (.single ⟨ev.u g, h2⟩)
      have hUnitTy : P.E[Γm] ⊢ Δ'.lam (Metalean.Checker.Value.PUnit.unit (punitHead P) fe.level) :
          (axMap Sigs.Prefix.refl (collapseTerm P fe) (teleAt ev.Φ g)).subst prev :=
        typeEqR_retype hpiEq hUnitLam
      have hσext : P.E[Γm] ⊢
          Subst.extend prev (Δ'.lam (Metalean.Checker.Value.PUnit.unit (punitHead P) fe.level)) ⊣
            (axMapCtx Sigs.Prefix.refl (collapseTerm P fe) Γ_exp).snoc
              (axMap Sigs.Prefix.refl (collapseTerm P fe) (teleAt ev.Φ g)) :=
        SubstEqR.extend hUnitTy hσm
      let hEq : fe.np + (ev.ordBefore m).length = fe.np + (ev.ordBefore (m + 1)).length := by
        rw [hlen]
      have hcast := substWF_castEnd_right hEq hσext
      have hfun : (fun v => (Subst.extend prev
            (Δ'.lam (Metalean.Checker.Value.PUnit.unit (punitHead P) fe.level)) v).rename
            (Fin.cast hEq)) =
          fun v : Var (fe.np + (m + 1)) =>
            if hv : v.val < fe.np + m then
              (prev ⟨v.val, hv⟩).rename (Fin.cast hEq)
            else
              (Δ'.lam (Metalean.Checker.Value.PUnit.unit (punitHead P) fe.level)).rename
                (Fin.cast hEq) := by
        funext v
        cases v using Fin.lastCases with
        | last =>
          have hnot : ¬ ((Fin.last (fe.np + m)).val < fe.np + m) := by simp
          simp only [Subst.extend_last, hnot, ↓reduceDIte]
        | cast v =>
          have hlt : v.castSucc.val < fe.np + m := v.isLt
          simp only [Subst.extend_castSucc, hlt, ↓reduceDIte]
          rfl
      rw [hfun] at hcast
      change P.E[_] ⊢ collapseSubst P ev (m + 1) hm ⊣ _
      rw [collapseSubst_succ_recursive P ev m hm arity Δ t κ hΔ hconv hExit hEq]
      exact hcast

/-- **C2 (`collapse_defeq`):** Every `fe.expEnv` derivation at `params↑ ++ Φ[0:m]`
collapses to a `P.E` derivation at `ordCtx P ev m hm`. -/
theorem collapse_defeq (P : Pred) {ℓ₀ p r : Nat} {fe : FormerEv P.E ℓ₀ (p + r)} {j : Fin (p + r)}
    (ev : CtorEv fe j) (m : Nat) (hm : m ≤ ev.nf)
    {e₁ e₂ t : Expr (famAxSigs P.ζ ℓ₀ (p + r)) ℓ₀ (fe.np + m)}
    (h : fe.expEnv[fe.paramsUp (p + r) ++ teleTake ev.Φ m hm] ⊢ e₁ ≡ e₂ : t) :
    P.E[ordCtx P ev m hm] ⊢ collapseExpr P ev m hm e₁ ≡ collapseExpr P ev m hm e₂ :
      collapseExpr P ev m hm t := by
  have h1 := axInst_sound (formerCollapseInst P fe) (fe.exp_to_tele h)
  exact h1.substitution (collapseSubst_wf P ev m hm).2

theorem collapse_typeEq (P : Pred) {ℓ₀ p r : Nat} {fe : FormerEv P.E ℓ₀ (p + r)} {j : Fin (p + r)}
    (ev : CtorEv fe j) (m : Nat) (hm : m ≤ ev.nf)
    {t₁ t₂ : Expr (famAxSigs P.ζ ℓ₀ (p + r)) ℓ₀ (fe.np + m)}
    (h : fe.expEnv[fe.paramsUp (p + r) ++ teleTake ev.Φ m hm] ⊢ t₁ ≡ t₂ typ) :
    P.E[ordCtx P ev m hm] ⊢ collapseExpr P ev m hm t₁ ≡ collapseExpr P ev m hm t₂ typ := by
  induction h with
  | single h =>
    obtain ⟨u, h⟩ := h
    exact .single ⟨u, collapse_defeq P ev m hm h⟩
  | tail _ h2 ih =>
    obtain ⟨u, h2⟩ := h2
    exact ih.trans (.single ⟨u, collapse_defeq P ev m hm h2⟩)

theorem collapse_teleWF (P : Pred) {ℓ₀ p r : Nat} {fe : FormerEv P.E ℓ₀ (p + r)} {j : Fin (p + r)}
    (ev : CtorEv fe j) (m : Nat) (hm : m ≤ ev.nf) {k : Nat} {Q : Level ℓ₀ → Prop}
    {Δ : Ctx (famAxSigs P.ζ ℓ₀ (p + r)) ℓ₀ (fe.np + m) (fe.np + m + k)}
    (h : TeleWF fe.expEnv Q (fe.paramsUp (p + r) ++ teleTake ev.Φ m hm) Δ) :
    TeleWF P.E Q (ordCtx P ev m hm) (collapseTele P ev m hm Δ) := by
  have h1 := axInst_teleWF (formerCollapseInst P fe) (fe.exp_to_tele_teleWF h)
  exact teleWFR_substN (collapseSubst_wf P ev m hm).2 h1

/-! ### 6. Connecting `ordCtx` to `(blockOf ...).ctors s c.ordinaryTele` and Consequences -/

private theorem collapseExpr_cast_eq (P : Pred) {ℓ₀ p r : Nat} {fe : FormerEv P.E ℓ₀ (p + r)}
    {j : Fin (p + r)} (ev : CtorEv fe j) {m₁ m₂ : Nat} (hm : m₁ = m₂)
    (h1 : m₁ ≤ ev.nf) (h2 : m₂ ≤ ev.nf)
    (e₁ : Expr (famAxSigs P.ζ ℓ₀ (p + r)) ℓ₀ (fe.np + m₁))
    (e₂ : Expr (famAxSigs P.ζ ℓ₀ (p + r)) ℓ₀ (fe.np + m₂))
    (he : e₁ = (congrArg (fe.np + ·) hm.symm) ▸ e₂)
    (hk : fe.np + (ev.ordBefore m₁).length = fe.np + (ev.ordBefore m₂).length) :
    (collapseExpr P ev m₁ h1 e₁).rename (Fin.cast hk) = collapseExpr P ev m₂ h2 e₂ := by
  subst hm
  cases he
  exact Expr.rename_id _

/-- Exact agreement between `ordCtx P ev m hm` and `I.params ++ (I.ctors s c).ordinaryTeleAux`. -/
theorem ordCtx_eq_ordinaryTeleAux (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length) :
    let I := blockOf P b syn bev
    let ev := bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))
    ∀ (m : Nat) (hm : m ≤ ev.nf),
      ordCtx P ev m hm =
        I.params ++ (I.ctors s c).ordinaryTeleAux (ev.ordBefore m).length (ev.ordBefore_le_ordFields m) := by
  intro I ev m
  induction m with
  | zero =>
    intro hm
    have h0 : (ev.ordBefore 0).length = 0 := by simp [CtorEv.ordBefore_zero]
    have hord : ∀ (k : Nat) (hk : k ≤ ev.ordFields.length) (hk0 : k = 0),
        I.params ++ (I.ctors s c).ordinaryTeleAux k hk =
          bev.fe.params.castEnd (by rw [hk0]; simp) := by
      intro k hk hk0; subst hk0; rfl
    rw [hord _ _ h0]
    rfl
  | succ m ih =>
    intro hm
    let g : Fin ev.nf := ⟨m, hm⟩
    have hm' : m ≤ ev.nf := Nat.le_of_succ_le hm
    have hprev := ih hm'
    unfold ordCtx
    dsimp only
    split
    · rename_i O hconv hExit
      have hnotRec : ev.isRec g = false := by simp [CtorEv.isRec, g, hExit]
      have hlen : (ev.ordBefore (m + 1)).length = (ev.ordBefore m).length + 1 := by
        have hs := ev.ordBefore_succ g
        change (ev.ordBefore (m + 1)).length = (ev.ordBefore m).length + if ev.isRec g then 0 else 1 at hs
        rw [hs, hnotRec]; rfl
      have hlt : (ev.ordBefore m).length < ev.ordFields.length := ev.ordBefore_lt_ordFields g hnotRec
      let f : Fin ev.ordFields.length := ⟨(ev.ordBefore m).length, hlt⟩
      have hfg : ev.ordFields[f] = g := ev.ordFields_get_ordBefore g hnotRec
      have hval : ((I.ctors s c).ordinary f).type = collapseExpr P ev m hm' O := by
        dsimp only [I, blockOf]
        have hoval := ev.ordVal_eq_of_exit f g hfg O hconv hExit
        exact collapseExpr_cast_eq P ev (congrArg Fin.val hfg)
          ev.ordFields[f].isLt.le hm' (ev.ordVal f) O hoval
          (congrArg (bev.fe.np + ·) (ev.ordBefore_ordFields_get f))
      have haux : ∀ (k₁ k₂ : Nat)
          (h1 : k₁ ≤ ((blockSig P b syn bev).ctors s c).nfields)
          (h2 : k₂ ≤ ((blockSig P b syn bev).ctors s c).nfields)
          (heq : k₂ = k₁ + 1),
          (I.params ++ (I.ctors s c).ordinaryTeleAux k₂ h2) =
            ((I.params ++ (I.ctors s c).ordinaryTeleAux k₁ h1).snoc
              ((I.ctors s c).ordinary ⟨k₁, by omega⟩).type).castEnd (by rw [heq]; omega) := by
        intro k₁ k₂ h1 h2 heq
        subst heq
        rfl
      rw [haux (ev.ordBefore m).length (ev.ordBefore (m + 1)).length (ev.ordBefore_le_ordFields m)
        (ev.ordBefore_le_ordFields (m + 1)) hlen, ← hprev, hval]
    · rename_i arity Δ t κ hΔ hconv hExit
      have hRec : ev.isRec g = true := by simp [CtorEv.isRec, g, hExit]
      have hlen : (ev.ordBefore (m + 1)).length = (ev.ordBefore m).length := by
        have hs := ev.ordBefore_succ g
        change (ev.ordBefore (m + 1)).length = (ev.ordBefore m).length + if ev.isRec g then 0 else 1 at hs
        rw [hs, hRec]; simp
      have haux : ∀ (k₁ k₂ : Nat) (h1 : k₁ ≤ ev.ordFields.length) (h2 : k₂ ≤ ev.ordFields.length)
          (heq : k₂ = k₁),
          (I.params ++ (I.ctors s c).ordinaryTeleAux k₂ h2) =
            (I.params ++ (I.ctors s c).ordinaryTeleAux k₁ h1).castEnd (by rw [heq]) := by
        intro k₁ k₂ h1 h2 heq
        subst heq
        rfl
      rw [haux (ev.ordBefore m).length (ev.ordBefore (m + 1)).length (ev.ordBefore_le_ordFields m)
        (ev.ordBefore_le_ordFields (m + 1)) hlen, ← hprev]

theorem ordCtx_full_eq (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length) :
    let I := blockOf P b syn bev
    let ev := bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))
    ordCtx P ev ev.nf (Nat.le_refl _) =
      (I.params ++ (I.ctors s c).ordinaryTele).castEnd
        (congrArg (bev.fe.np + ·) (congrArg List.length ev.ordBefore_full).symm) := by
  intro I ev
  rw [ordCtx_eq_ordinaryTeleAux P b syn bev s c ev.nf (Nat.le_refl _)]
  have hcast : ∀ (k₁ k₂ : Nat) (hk : k₁ = k₂) (h1 : k₁ ≤ ev.ordFields.length) (h2 : k₂ ≤ ev.ordFields.length),
      I.params ++ (I.ctors s c).ordinaryTeleAux k₁ h1 =
        (I.params ++ (I.ctors s c).ordinaryTeleAux k₂ h2).castEnd (congrArg (bev.fe.np + ·) hk.symm) := by
    intro k₁ k₂ hk _ _
    subst hk; rfl
  exact hcast (ev.ordBefore ev.nf).length ev.ordFields.length (congrArg List.length ev.ordBefore_full)
    (ev.ordBefore_le_ordFields ev.nf) (Nat.le_refl _)

/-- **consequence 1 (`primary_ordinary_fieldWF`):** Every ordinary field of every primary
constructor of `blockOf` satisfies `FieldWF` in `P.E`. -/
theorem primary_ordinary_fieldWF (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length)
    (f : Fin ((blockSig P b syn bev).ctors s c).nfields) :
    let I := blockOf P b syn bev
    FieldWF P.E (I.params ++ (I.ctors s c).ordinaryTeleAux f.val (by omega)) ((I.ctors s c).ordinary f) := by
  intro I
  let ev := bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))
  let g : Fin ev.nf := ev.ordFields[f]
  have hnotRec : ev.isRec g = false := ev.ordFields_get_isRec f
  have hpos : (ev.ordBefore g.val).length = f.val := ev.ordBefore_ordFields_get f
  have hctx := ordCtx_eq_ordinaryTeleAux P b syn bev s c g.val g.isLt.le
  have hcol : P.E[ordCtx P ev g.val g.isLt.le] ⊢
      collapseExpr P ev g.val g.isLt.le (ev.ordVal f) : .sort (ev.u g) := by
    cases hExit : ev.exit g with
    | ordinary O hconv =>
      have hoval := ev.ordVal_eq_of_exit f g rfl O hconv hExit
      simp only [hoval]
      exact (collapse_defeq P ev g.val g.isLt.le hconv).right
    | recursive _ _ _ _ _ _ =>
      have : ev.isRec g = true := by simp [CtorEv.isRec, hExit]
      rw [hnotRec] at this; cases this
  constructor
  dsimp only [I, blockOf]
  have hcast : ∀ (k₁ k₂ : Nat) (hk : k₁ = k₂) (h1 : k₁ ≤ ev.ordFields.length) (h2 : k₂ ≤ ev.ordFields.length)
      (e : Expr P.ζ syn.universes.length (bev.fe.np + k₁)) (u : Level syn.universes.length),
      (P.E[I.params ++ (I.ctors s c).ordinaryTeleAux k₁ h1] ⊢ e : .sort u) →
      (P.E[I.params ++ (I.ctors s c).ordinaryTeleAux k₂ h2] ⊢
        e.rename (Fin.cast (congrArg (bev.fe.np + ·) hk)) : .sort u) := by
    intro k₁ k₂ hk h1 h2 e u he
    subst hk
    have hid : (Fin.cast (congrArg (bev.fe.np + ·) (rfl : k₁ = k₁))) = Ren.id := rfl
    rw [hid, Expr.rename_id]
    exact he
  rw [hctx] at hcol
  exact hcast (ev.ordBefore g.val).length f.val hpos (ev.ordBefore_le_ordFields g.val) f.isLt.le _ _ hcol

/-- Helper: `I.params ++ (I.ctors s c).ordinaryTeleAux k hk` is well-formed in `P.E`. -/
theorem ordinaryTeleAux_ctxWF (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length) :
    let I := blockOf P b syn bev
    ∀ (k : Nat) (hk : k ≤ ((blockSig P b syn bev).ctors s c).nfields),
      P.E[I.params ++ (I.ctors s c).ordinaryTeleAux k hk] ⊢ ok := by
  intro I k
  induction k with
  | zero =>
    intro _
    have h := bev.fe.params_wf.appendCtxWF .nil
    rw [Tele.nil_append] at h
    exact h
  | succ k ih =>
    intro hk
    have hprev := ih (Nat.le_of_succ_le hk)
    have hfd := primary_ordinary_fieldWF P b syn bev s c ⟨k, hk⟩
    exact hprev.snoc ⟨_, hfd.typeExact⟩

/-- Weaken a `Defeq` from a prefix `ordinaryTeleAux k hk` to the full `ordinaryTele`. -/
private theorem defeq_wk_ordinaryTele (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length) :
    let I := blockOf P b syn bev
    ∀ (k : Nat) (hk : k ≤ ((blockSig P b syn bev).ctors s c).nfields)
      {e₁ e₂ t : Expr P.ζ syn.universes.length (bev.fe.np + k)},
      (P.E[I.params ++ (I.ctors s c).ordinaryTeleAux k hk] ⊢ e₁ ≡ e₂ : t) →
      (P.E[I.params ++ (I.ctors s c).ordinaryTele] ⊢
        e₁.rename (Fin.castLE (Nat.add_le_add_left hk bev.fe.np)) ≡
        e₂.rename (Fin.castLE (Nat.add_le_add_left hk bev.fe.np)) :
        t.rename (Fin.castLE (Nat.add_le_add_left hk bev.fe.np))) := by
  intro I k hk
  have hstep : ∀ (d : Nat) (hd : k + d ≤ ((blockSig P b syn bev).ctors s c).nfields)
      {e₁ e₂ t : Expr P.ζ syn.universes.length (bev.fe.np + k)},
      (P.E[I.params ++ (I.ctors s c).ordinaryTeleAux k hk] ⊢ e₁ ≡ e₂ : t) →
      (P.E[I.params ++ (I.ctors s c).ordinaryTeleAux (k + d) hd] ⊢
        e₁.rename (Fin.castLE (show bev.fe.np + k ≤ bev.fe.np + (k + d) by omega)) ≡
        e₂.rename (Fin.castLE (show bev.fe.np + k ≤ bev.fe.np + (k + d) by omega)) :
        t.rename (Fin.castLE (show bev.fe.np + k ≤ bev.fe.np + (k + d) by omega))) := by
    intro d
    induction d with
    | zero =>
      intro hd e₁ e₂ t he
      have hid : (Fin.castLE (show bev.fe.np + k ≤ bev.fe.np + (k + 0) by omega)) = Ren.id :=
        funext fun v => Fin.ext rfl
      rw [hid, Expr.rename_id, Expr.rename_id, Expr.rename_id]
      exact he
    | succ d ih =>
      intro hd e₁ e₂ t he
      have hprev := ih (Nat.le_of_succ_le hd) he
      have hwk := hprev.wk (((I.ctors s c).ordinary ⟨k + d, hd⟩).type)
      have hren : (Ren.wkFrom (bev.fe.np + (k + d))).comp
            (Fin.castLE (show bev.fe.np + k ≤ bev.fe.np + (k + d) by omega)) =
          (Fin.castLE (show bev.fe.np + k ≤ bev.fe.np + (k + (d + 1)) by omega) :
            Ren (bev.fe.np + k) (bev.fe.np + (k + (d + 1)))) := by
        funext v
        apply Fin.ext
        have hlt : v.val < bev.fe.np + (k + d) := by omega
        simp [Ren.comp, Ren.wkFrom, hlt]
      simp only [Expr.wk, Expr.wkFrom, Expr.rename_rename] at hwk
      rw [hren] at hwk
      exact hwk
  intro e₁ e₂ t he
  have hfull := hstep (((blockSig P b syn bev).ctors s c).nfields - k) (by omega) he
  have hsub : k + (((blockSig P b syn bev).ctors s c).nfields - k) = ((blockSig P b syn bev).ctors s c).nfields :=
    by omega
  have hcast : ∀ (m₁ m₂ : Nat) (hm : m₁ = m₂)
      (h1 : m₁ ≤ ((blockSig P b syn bev).ctors s c).nfields)
      (h2 : m₂ ≤ ((blockSig P b syn bev).ctors s c).nfields)
      (hle1 : bev.fe.np + k ≤ bev.fe.np + m₁) (hle2 : bev.fe.np + k ≤ bev.fe.np + m₂),
      (P.E[I.params ++ (I.ctors s c).ordinaryTeleAux m₁ h1] ⊢
        e₁.rename (Fin.castLE hle1) ≡ e₂.rename (Fin.castLE hle1) : t.rename (Fin.castLE hle1)) →
      (P.E[I.params ++ (I.ctors s c).ordinaryTeleAux m₂ h2] ⊢
        e₁.rename (Fin.castLE hle2) ≡ e₂.rename (Fin.castLE hle2) : t.rename (Fin.castLE hle2)) := by
    intro m₁ m₂ hm _ _ _ _ h
    subst hm; exact h
  exact hcast _ _ hsub (by omega) (Nat.le_refl _) (by omega) (Nat.add_le_add_left hk bev.fe.np) hfull

/-- Weaken a `TeleWF` from a prefix `ordinaryTeleAux k hk` to the full `ordinaryTele`. -/
theorem teleWF_wk_ordinaryTele (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length)
    (k : Nat) (hk : k ≤ ((blockSig P b syn bev).ctors s c).nfields)
    {Q : Level syn.universes.length → Prop} {arity : Nat}
    {Δ : Ctx P.ζ syn.universes.length (bev.fe.np + k) (bev.fe.np + k + arity)}
    (hΔ : TeleWF P.E Q ((blockOf P b syn bev).params ++ ((blockOf P b syn bev).ctors s c).ordinaryTeleAux k hk) Δ) :
    TeleWF P.E Q ((blockOf P b syn bev).params ++ ((blockOf P b syn bev).ctors s c).ordinaryTele)
      (Ctx.renameN (Fin.castLE (Nat.add_le_add_left hk bev.fe.np)) Δ) := by
  let I := blockOf P b syn bev
  let ρ : Ren (bev.fe.np + k) (bev.fe.np + ((blockSig P b syn bev).ctors s c).nfields) :=
    Fin.castLE (Nat.add_le_add_left hk bev.fe.np)
  have hΓ_k := ordinaryTeleAux_ctxWF P b syn bev s c k hk
  have hρ : P.E[I.params ++ (I.ctors s c).ordinaryTele] ⊢
      (fun v => Expr.var (ρ v)) ⊣ (I.params ++ (I.ctors s c).ordinaryTeleAux k hk) := by
    intro v
    obtain ⟨u, hu⟩ := hΓ_k.get v
    have hv := Defeq.var hu
    have hwk := defeq_wk_ordinaryTele P b syn bev s c k hk hv
    simpa [Expr.subst_vars, ρ] using hwk
  have hsub := teleWFR_substN hρ hΔ
  have hCtxEq : ∀ {m : Nat} (Θ : Ctx P.ζ syn.universes.length (bev.fe.np + k) (bev.fe.np + k + m)),
      Ctx.substN (fun v => Expr.var (ρ v)) m Θ = Ctx.renameN ρ Θ := by
    intro m Θ
    induction Θ using Tele.addInduction with
    | nil => rfl
    | snoc m Θ₀ t ih =>
      change (Ctx.substN (fun v => Expr.var (ρ v)) m Θ₀).snoc
          (t.subst (Subst.liftN (fun v => Expr.var (ρ v)) m)) =
        (Ctx.renameN ρ Θ₀).snoc (t.rename (ρ.liftN m))
      rw [ih, Subst.liftN_vars, Expr.subst_vars]
  rwa [hCtxEq] at hsub

/-- **consequence 2a (`primary_recursive_teleWF`):** For any level predicate `Q` respected by
the recursive exit's argument telescope `Δ` in `fe.expEnv`, the collapsed recursive field telescope
`((blockOf ...).ctors s c).recursive f.tele` satisfies `TeleWF P.E Q` over `I.params ++ ordinaryTele`. -/
theorem primary_recursive_teleWF (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length)
    (f : Fin ((blockSig P b syn bev).ctors s c).nrecFields)
    {Q : Level syn.universes.length → Prop}
    (hQ : let ev := bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))
      let g := ev.recFields[f]
      TeleWF bev.fe.expEnv Q (bev.fe.paramsUp (b.types.length + syn.registry.length) ++
        teleTake ev.Φ g.val g.isLt.le) (ev.recTele f)) :
    let I := blockOf P b syn bev
    TeleWF P.E Q (I.params ++ (I.ctors s c).ordinaryTele) (((I.ctors s c).recursive f).tele) := by
  intro I
  let ev := bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))
  let g := ev.recFields[f]
  have hcol := collapse_teleWF P ev g.val g.isLt.le hQ
  rw [ordCtx_eq_ordinaryTeleAux P b syn bev s c g.val g.isLt.le] at hcol
  exact teleWF_wk_ordinaryTele P b syn bev s c (ev.ordBefore g.val).length (ev.ordBefore_le_ordFields g.val) hcol

/-- Helper: `collapseSubst` preserves the first `fe.np` parameter variables identically. -/
theorem collapseSubst_param (P : Pred) {ℓ₀ p r : Nat} {fe : FormerEv P.E ℓ₀ (p + r)} {j : Fin (p + r)}
    (ev : CtorEv fe j) :
    ∀ (m : Nat) (hm : m ≤ ev.nf) (q : Fin fe.np),
      collapseSubst P ev m hm ⟨q.val, by omega⟩ = .var ⟨q.val, by omega⟩
  | 0, _, q => by
    unfold collapseSubst
    rfl
  | m + 1, hm, q => by
    cases hExit : ev.exit ⟨m, hm⟩ with
    | ordinary O hconv =>
      have hlen : (ev.ordBefore (m + 1)).length = (ev.ordBefore m).length + 1 := by
        have hs := ev.ordBefore_succ ⟨m, hm⟩
        change (ev.ordBefore (m + 1)).length = (ev.ordBefore m).length + if ev.isRec ⟨m, hm⟩ then 0 else 1 at hs
        rw [hs]; simp [CtorEv.isRec, hExit]
      rw [collapseSubst_succ_ordinary P ev m hm O hconv hExit (by rw [hlen]; omega) (by rw [hlen]; omega)]
      have hlt : q.val < fe.np + m := by omega
      simp only [hlt, ↓reduceDIte]
      rw [collapseSubst_param P ev m (Nat.le_of_succ_le hm) q]
      rfl
    | recursive arity Δ t κ hΔ hconv =>
      have hlen : (ev.ordBefore (m + 1)).length = (ev.ordBefore m).length := by
        have hs := ev.ordBefore_succ ⟨m, hm⟩
        change (ev.ordBefore (m + 1)).length = (ev.ordBefore m).length + if ev.isRec ⟨m, hm⟩ then 0 else 1 at hs
        rw [hs]; simp [CtorEv.isRec, hExit]
      rw [collapseSubst_succ_recursive P ev m hm arity Δ t κ hΔ hconv hExit (by rw [hlen])]
      have hlt : q.val < fe.np + m := by omega
      simp only [hlt, ↓reduceDIte]
      rw [collapseSubst_param P ev m (Nat.le_of_succ_le hm) q]
      rfl

/-- Predecessor-level index tuple for recursive field `f` of primary constructor `(s, c)`. -/
def primaryRecIdxPre (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length)
    (f : Fin ((blockSig P b syn bev).ctors s c).nrecFields)
    (i : Fin ((blockSig P b syn bev).allNindices (((blockSig P b syn bev).ctors s c).recursiveTarget f))) :
    Expr P.ζ syn.universes.length
      (bev.fe.np + ((blockSig P b syn bev).ctors s c).nfields +
        ((blockSig P b syn bev).ctors s c).recursiveArity f) :=
  let ev := bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))
  let g := ev.recFields[f]
  let arity := ev.recArity f
  let hbase : bev.fe.np + (ev.ordBefore g.val).length ≤ bev.fe.np + ev.ordFields.length :=
    Nat.add_le_add_left (ev.ordBefore_le_ordFields g.val) _
  let κ_i := ev.recIndices f (i.cast (blockSig_allNindices_toSortIdx P b syn bev _))
  ((axMap Sigs.Prefix.refl (collapseTerm P bev.fe) κ_i).subst
    ((collapseSubst P ev g.val g.isLt.le).liftN arity)).rename (Ren.liftN (Fin.castLE hbase) arity)

theorem primaryRecIdxPre_map_eq (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length)
    (f : Fin ((blockSig P b syn bev).ctors s c).nrecFields)
    (i : Fin ((blockSig P b syn bev).allNindices (((blockSig P b syn bev).ctors s c).recursiveTarget f))) :
    (((blockOf P b syn bev).ctors s c).recursive f).indices i =
      (primaryRecIdxPre P b syn bev s c f i).map (.step .refl) := rfl

theorem recExitAux_eq {ζ₀ : Sigs} {E₀ : Env ζ₀} {ℓ₀ p r : Nat}
    {fe : FormerEv E₀ ℓ₀ (p + r)} {j : Fin (p + r)} (ev : CtorEv fe j)
    (g : Fin ev.nf) (hg : ev.isRec g = true)
    {arity : Nat} {Δ : Ctx (famAxSigs ζ₀ ℓ₀ (p + r)) ℓ₀ (fe.np + g.val) (fe.np + g.val + arity)}
    {t' : Fin (p + r)} {κ : Fin (fe.nidx t') → Expr (famAxSigs ζ₀ ℓ₀ (p + r)) ℓ₀ (fe.np + g.val + arity)}
    {hΔ : TeleWF fe.expEnv (fun _ => True) (fe.paramsUp (p + r) ++ teleTake ev.Φ g.val g.isLt.le) Δ}
    {hconv : fe.expEnv[fe.paramsUp (p + r) ++ teleTake ev.Φ g.val g.isLt.le] ⊢
      ev.Φw g ≡ Δ.pi ((famAxConst ζ₀ ℓ₀ (p + r) t').apps (Fin.append (paramVars fe.np (by omega)) κ)) :
      .sort (ev.u g)}
    (hExit : ev.exit g = .recursive arity Δ t' κ hΔ hconv) :
    ev.recExitAux g hg = ⟨arity, t', Δ, κ⟩ := by
  unfold CtorEv.recExitAux
  split
  · rename_i _ _ h'
    rw [hExit] at h'; cases h'
  · rename_i _ _ _ _ _ _ h'
    rw [hExit] at h'; cases h'; rfl

theorem recExit_spec {ζ₀ : Sigs} {E₀ : Env ζ₀} {ℓ₀ p r : Nat}
    {fe : FormerEv E₀ ℓ₀ (p + r)} {j : Fin (p + r)} (ev : CtorEv fe j)
    (g : Fin ev.nf) (hg : ev.isRec g = true) :
    let ex := ev.recExitAux g hg
    TeleWF fe.expEnv (fun _ => True) (fe.paramsUp (p + r) ++ teleTake ev.Φ g.val g.isLt.le) ex.tele ∧
    (fe.expEnv[fe.paramsUp (p + r) ++ teleTake ev.Φ g.val g.isLt.le] ⊢
      ev.Φw g ≡ ex.tele.pi ((famAxConst ζ₀ ℓ₀ (p + r) ex.target).apps
        (Fin.append (paramVars fe.np (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))) ex.idx)) :
      .sort (ev.u g)) := by
  cases hExit : ev.exit g with
  | ordinary O hconv =>
    have : ev.isRec g = false := by simp [CtorEv.isRec, hExit]
    rw [hg] at this; cases this
  | recursive arity Δ t' κ hΔ hconv =>
    have haux : ∀ (ex : Leap.SessionTheory.RecExit fe g.val), ex = ⟨arity, t', Δ, κ⟩ →
        TeleWF fe.expEnv (fun _ => True) (fe.paramsUp (p + r) ++ teleTake ev.Φ g.val g.isLt.le) ex.tele ∧
        (fe.expEnv[fe.paramsUp (p + r) ++ teleTake ev.Φ g.val g.isLt.le] ⊢
          ev.Φw g ≡ ex.tele.pi ((famAxConst ζ₀ ℓ₀ (p + r) ex.target).apps
            (Fin.append (paramVars fe.np (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))) ex.idx)) :
          .sort (ev.u g)) := by
      intro ex heq; subst heq; exact ⟨hΔ, hconv⟩
    exact haux (ev.recExitAux g hg) (recExitAux_eq ev g hg hExit)

theorem ren_liftN_castAdd_apply {m n : Nat} (ρ : Ren m n) :
    ∀ (k : Nat) (v : Var m), ρ.liftN k (v.castAdd k) = (ρ v).castAdd k
  | 0, _ => rfl
  | k + 1, v => by
    change (ρ.liftN k).lift (v.castAdd k).castSucc = ((ρ v).castAdd k).castSucc
    have hlt : ((v.castAdd k).castSucc : Fin (m + k + 1)).val < m + k := by simp; omega
    simp only [Ren.lift, hlt, ↓reduceDIte]
    exact congrArg Fin.castSucc (ren_liftN_castAdd_apply ρ k v)

/-- **consequence 2b (`primary_recursive_indices_pre`):** The collapsed predecessor indices
`primaryRecIdxPre` of recursive field `f` of primary constructor `(s, c)` form a `SubstWF` against
`bev.fe.params ++ bev.fe.indices (ev.recTargetFin f)` in `P.E`. -/
theorem primary_recursive_indices_pre (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length)
    (f : Fin ((blockSig P b syn bev).ctors s c).nrecFields) :
    let I := blockOf P b syn bev
    let ev := bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))
    let t := ev.recTargetFin f
    P.E[I.params ++ (I.ctors s c).ordinaryTele ++ ((I.ctors s c).recursive f).tele] ⊢
      Fin.append
        (fun p : Fin bev.fe.np => Expr.var ⟨p.val, by dsimp [blockSig]; omega⟩)
        (fun i : Fin (bev.fe.nidx t) =>
          primaryRecIdxPre P b syn bev s c f (i.cast (blockSig_allNindices_toSortIdx P b syn bev t).symm)) ⊣
      (bev.fe.params ++ bev.fe.indices t) := by
  intro I ev t
  let g := ev.recFields[f]
  have ⟨hΔ, hconv⟩ := recExit_spec ev g (ev.recFields_get_isRec f)
  let Γ_exp := bev.fe.paramsUp (b.types.length + syn.registry.length) ++ teleTake ev.Φ g.val g.isLt.le
  have hΓexp_wf : bev.fe.teleEnv[Γ_exp] ⊢ ok := bev.fe.exp_to_tele_ctxWF (ev.ctxWF_prefix g.val g.isLt.le)
  have hΓexpΔ_wf : bev.fe.teleEnv[Γ_exp ++ ev.recTele f] ⊢ ok :=
    (bev.fe.exp_to_tele_teleWF hΔ).appendCtxWF hΓexp_wf
  have ⟨_, hBody⟩ := pi_body_sort (bev.fe.exp_to_tele hconv.right)
  have ⟨hArgs_exp, _⟩ := famAx_apps_inv P.wf bev.fe hΓexpΔ_wf t (paramVars bev.fe.np (by omega))
    (ev.recIndices f) hBody
  -- Collapse into `ordCtx P ev g.val _ ++ collapseTele P ev g.val _ (ev.recTele f)`
  have hΔ_src : TeleWF P.E (fun _ => True)
      (axMapCtx Sigs.Prefix.refl (collapseTerm P bev.fe) Γ_exp)
      (axMapCtx Sigs.Prefix.refl (collapseTerm P bev.fe) (ev.recTele f)) :=
    axInst_teleWF (formerCollapseInst P bev.fe) (bev.fe.exp_to_tele_teleWF hΔ)
  have hΔ_col : TeleWF P.E (fun _ => True) (ordCtx P ev g.val g.isLt.le)
      (collapseTele P ev g.val g.isLt.le (ev.recTele f)) :=
    teleWFR_substN (collapseSubst_wf P ev g.val g.isLt.le).2 hΔ_src
  have hσ_lift : P.E[ordCtx P ev g.val g.isLt.le ++ collapseTele P ev g.val g.isLt.le (ev.recTele f)] ⊢
      (collapseSubst P ev g.val g.isLt.le).liftN (ev.recArity f) ⊣
      axMapCtx Sigs.Prefix.refl (collapseTerm P bev.fe) (Γ_exp ++ ev.recTele f) := by
    rw [axMapCtx_append]
    exact SubstEqR.liftN hΔ_src (collapseSubst_wf P ev g.val g.isLt.le).2
  have hArgs_col : P.E[ordCtx P ev g.val g.isLt.le ++ collapseTele P ev g.val g.isLt.le (ev.recTele f)] ⊢
      (fun w => (axMap Sigs.Prefix.refl (collapseTerm P bev.fe)
        (Fin.append (paramVars bev.fe.np (by omega)) (ev.recIndices f) w)).subst
        ((collapseSubst P ev g.val g.isLt.le).liftN (ev.recArity f))) ⊣
      (bev.fe.params ++ bev.fe.indices t) := by
    intro w
    have hw := (axInst_sound (formerCollapseInst P bev.fe) (hArgs_exp w)).substitution hσ_lift
    change P.E[ordCtx P ev g.val g.isLt.le ++ collapseTele P ev g.val g.isLt.le (ev.recTele f)] ⊢
      (axMap Sigs.Prefix.refl (collapseTerm P bev.fe)
        (Fin.append (paramVars bev.fe.np (by omega)) (ev.recIndices f) w)).subst
        ((collapseSubst P ev g.val g.isLt.le).liftN (ev.recArity f)) :
      (axMap Sigs.Prefix.refl (collapseTerm P bev.fe)
        ((((bev.fe.params ++ bev.fe.indices t).map (famAxPrefix P.ζ syn.universes.length
          (b.types.length + syn.registry.length))).get w).subst
          (Fin.append (paramVars bev.fe.np (by omega)) (ev.recIndices f)))).subst
        ((collapseSubst P ev g.val g.isLt.le).liftN (ev.recArity f)) at hw
    have hctx_get : axMap Sigs.Prefix.refl (collapseTerm P bev.fe)
        (((bev.fe.params ++ bev.fe.indices t).map (famAxPrefix P.ζ syn.universes.length
          (b.types.length + syn.registry.length))).get w) =
        (bev.fe.params ++ bev.fe.indices t).get w := by
      rw [Ctx.get_map, axMap_of_prefix]
      exact (Expr.functor syn.universes.length _).map_id_apply P.ζ _
    rw [← axMap_subst, hctx_get] at hw
    simpa [Expr.subst_subst] using hw
  -- Weaken from `ordCtx P ev g.val _ ++ collapseTele` to `I.params ++ ordinaryTele ++ rec.tele`
  rw [ordCtx_eq_ordinaryTeleAux P b syn bev s c g.val g.isLt.le] at hArgs_col hΔ_col
  let hbase : bev.fe.np + (ev.ordBefore g.val).length ≤ bev.fe.np + ev.ordFields.length :=
    Nat.add_le_add_left (ev.ordBefore_le_ordFields g.val) _
  let ρ : Ren (bev.fe.np + (ev.ordBefore g.val).length) (bev.fe.np + ev.ordFields.length) := Fin.castLE hbase
  have hΓ_ord := ordinaryTeleAux_ctxWF P b syn bev s c (ev.ordBefore g.val).length
    (ev.ordBefore_le_ordFields g.val)
  have hρ_wf : P.E[I.params ++ (I.ctors s c).ordinaryTele] ⊢
      (fun v => Expr.var (ρ v)) ⊣ (I.params ++ (I.ctors s c).ordinaryTeleAux (ev.ordBefore g.val).length
        (ev.ordBefore_le_ordFields g.val)) := by
    intro v
    obtain ⟨u, hu⟩ := hΓ_ord.get v
    have hv := Defeq.var hu
    have hwk := defeq_wk_ordinaryTele P b syn bev s c (ev.ordBefore g.val).length
      (ev.ordBefore_le_ordFields g.val) hv
    simpa [Expr.subst_vars, ρ] using hwk
  have hρ_lift : P.E[I.params ++ (I.ctors s c).ordinaryTele ++ ((I.ctors s c).recursive f).tele] ⊢
      (fun v => Expr.var (ρ.liftN (ev.recArity f) v)) ⊣
      (I.params ++ (I.ctors s c).ordinaryTeleAux (ev.ordBefore g.val).length (ev.ordBefore_le_ordFields g.val) ++
        collapseTele P ev g.val g.isLt.le (ev.recTele f)) := by
    have hCtxEq : Ctx.substN (fun v => Expr.var (ρ v)) (ev.recArity f)
        (collapseTele P ev g.val g.isLt.le (ev.recTele f)) =
        ((I.ctors s c).recursive f).tele := by
      have hgen : ∀ {m : Nat} (Θ : Ctx P.ζ syn.universes.length (bev.fe.np + (ev.ordBefore g.val).length)
            (bev.fe.np + (ev.ordBefore g.val).length + m)),
          Ctx.substN (fun v => Expr.var (ρ v)) m Θ = Ctx.renameN ρ Θ := by
        intro m Θ
        induction Θ using Tele.addInduction with
        | nil => rfl
        | snoc m Θ₀ t₀ ih =>
          change (Ctx.substN (fun v => Expr.var (ρ v)) m Θ₀).snoc
              (t₀.subst (Subst.liftN (fun v => Expr.var (ρ v)) m)) =
            (Ctx.renameN ρ Θ₀).snoc (t₀.rename (ρ.liftN m))
          rw [ih, Subst.liftN_vars, Expr.subst_vars]
      exact hgen (collapseTele P ev g.val g.isLt.le (ev.recTele f))
    have hlift := SubstEqR.liftN hΔ_col hρ_wf
    rw [hCtxEq, Subst.liftN_vars] at hlift
    exact hlift
  intro w
  have hw := (hArgs_col w).substitution hρ_lift
  have hsubEq : (fun u => ((axMap Sigs.Prefix.refl (collapseTerm P bev.fe)
      (Fin.append (paramVars bev.fe.np (by omega)) (ev.recIndices f) u)).subst
      ((collapseSubst P ev g.val g.isLt.le).liftN (ev.recArity f))).subst
      (fun v => Expr.var (ρ.liftN (ev.recArity f) v))) =
    Fin.append
      (fun p : Fin bev.fe.np => Expr.var ⟨p.val, by dsimp [blockSig]; omega⟩)
      (fun i : Fin (bev.fe.nidx t) =>
        primaryRecIdxPre P b syn bev s c f (i.cast (blockSig_allNindices_toSortIdx P b syn bev t).symm)) := by
    funext u
    rw [Expr.subst_vars]
    cases u using Fin.addCases with
    | left p =>
      rw [Fin.append_left]
      dsimp only [paramVars]
      have hlift_p : ((collapseSubst P ev g.val g.isLt.le).liftN (ev.recArity f))
          (Fin.castLE (by omega) p) = .var ⟨p.val, by omega⟩ := by
        have h1 : (Fin.castLE (by omega) p : Var (bev.fe.np + g.val + ev.recArity f)) =
            Fin.castAdd (ev.recArity f) ⟨p.val, by omega⟩ := Fin.ext rfl
        rw [h1, Subst.liftN_castAdd, collapseSubst_param P ev g.val g.isLt.le p]
        rw [Expr.wkN_eq_rename]
        rfl
      change (((collapseSubst P ev g.val g.isLt.le).liftN (ev.recArity f))
        (Fin.castLE (by omega) p)).rename (ρ.liftN (ev.recArity f)) = _
      rw [hlift_p]
      have hren : (ρ.liftN (ev.recArity f)) ⟨p.val, by omega⟩ = ⟨p.val, by omega⟩ := by
        have h1 : (⟨p.val, by omega⟩ : Var (bev.fe.np + (ev.ordBefore g.val).length + ev.recArity f)) =
            Fin.castAdd (ev.recArity f) ⟨p.val, by omega⟩ := Fin.ext rfl
        rw [h1, ren_liftN_castAdd_apply]
        rfl
      exact (congrArg Expr.var hren).trans
        (Fin.append_left (fun p : Fin bev.fe.np => Expr.var ⟨p.val, by dsimp [blockSig]; omega⟩)
          (fun i : Fin (bev.fe.nidx t) =>
            primaryRecIdxPre P b syn bev s c f (i.cast (blockSig_allNindices_toSortIdx P b syn bev t).symm)) p).symm
    | right i =>
      simp only [Fin.append_right, primaryRecIdxPre]
      have hcast : (i.cast (blockSig_allNindices_toSortIdx P b syn bev t).symm).cast
          (blockSig_allNindices_toSortIdx P b syn bev t) = i := Fin.ext rfl
      rw [hcast]
  have h1 := congrFun hsubEq w
  rw [h1] at hw
  have hty : ((Ctx.get w (bev.fe.params ++ bev.fe.indices t)).subst
      (fun u => (axMap Sigs.Prefix.refl (collapseTerm P bev.fe)
        (Fin.append (paramVars bev.fe.np (by omega)) (ev.recIndices f) u)).subst
        ((collapseSubst P ev g.val g.isLt.le).liftN (ev.recArity f)))).subst
      (fun v => Expr.var (ρ.liftN (ev.recArity f) v)) =
    (Ctx.get w (bev.fe.params ++ bev.fe.indices t)).subst
      (Fin.append (fun p : Fin bev.fe.np => Expr.var ⟨p.val, by dsimp [blockSig]; omega⟩)
        (fun i : Fin (bev.fe.nidx t) =>
          primaryRecIdxPre P b syn bev s c f (i.cast (blockSig_allNindices_toSortIdx P b syn bev t).symm))) := by
    rw [Expr.subst_subst]
    exact congrArg (Expr.subst · _) hsubEq
  rwa [hty] at hw

/-- Helper: substituting `Fin.append ps is` into `Ctx.get (Fin.natAdd a f) (Γ ++ Δ)` equals
substituting the prefix `Fin.append ps (is ∘ castLE)` into `Δ.proj f`. -/
theorem ctx_get_append_subst {ζ : Sigs} {ℓ a k n : Nat}
    (Γ : Ctx ζ ℓ 0 a) (Δ : Ctx ζ ℓ a (a + k))
    (ps : Fin a → Expr ζ ℓ n) (is : Fin k → Expr ζ ℓ n) (f : Fin k) :
    (Ctx.get (Fin.natAdd a f) (Γ ++ Δ)).subst (Fin.append ps is) =
      (Δ.proj f).subst (Fin.append ps fun prev => is (prev.castLE f.isLt.le)) := by
  induction Δ using Tele.addInduction with
  | nil => exact Fin.elim0 f
  | snoc k Δ₀ t ih =>
    cases f using Fin.lastCases with
    | last =>
      rw [Tele.append_snoc, Ctx.proj_last]
      have hlast : Fin.natAdd a (Fin.last k) = Fin.last (a + k) := Fin.ext rfl
      rw [hlast, Ctx.get_last]
      simp only [Expr.wk, Expr.wkFrom, Expr.rename_subst]
      congr 1
      funext v
      dsimp only [Subst.precomp]
      cases v using Fin.addCases with
      | left p =>
        have hlt : p.val < a + k := by omega
        have h1 : Ren.wkFrom (a + k) (Fin.castAdd k p) = Fin.castAdd (k + 1) p := by
          apply Fin.ext; simp [Ren.wkFrom, hlt]
        rw [h1, Fin.append_left]
        exact (Fin.append_left _ _ _).symm
      | right j =>
        have hlt : a + j.val < a + k := by omega
        have h1 : Ren.wkFrom (a + k) (Fin.natAdd a j) = Fin.natAdd a j.castSucc := by
          apply Fin.ext; simp [Ren.wkFrom, hlt]
        rw [h1, Fin.append_right]
        exact (Fin.append_right ps (fun prev => is (prev.castLE (Fin.last k).isLt.le)) j).symm
    | cast f =>
      rw [Tele.append_snoc, Ctx.proj_castSucc]
      have hcast : Fin.natAdd a f.castSucc = (Fin.natAdd a f).castSucc := Fin.ext rfl
      rw [hcast, Ctx.get_castSucc]
      simp only [Expr.wk, Expr.wkFrom, Expr.rename_subst]
      have hcomp : Subst.precomp (Fin.append ps is) (Ren.wkFrom (a + k)) =
          Fin.append ps (fun j : Fin k => is j.castSucc) := by
        funext v
        dsimp only [Subst.precomp]
        cases v using Fin.addCases with
        | left p =>
          have hlt : p.val < a + k := by omega
          have h1 : Ren.wkFrom (a + k) (Fin.castAdd k p) = Fin.castAdd (k + 1) p := by
            apply Fin.ext; simp [Ren.wkFrom, hlt]
          rw [h1, Fin.append_left, Fin.append_left]
        | right j =>
          have hlt : a + j.val < a + k := by omega
          have h1 : Ren.wkFrom (a + k) (Fin.natAdd a j) = Fin.natAdd a j.castSucc := by
            apply Fin.ext; simp [Ren.wkFrom, hlt]
          rw [h1, Fin.append_right, Fin.append_right]
      rw [hcomp, ih (fun j => is j.castSucc)]
      rfl

/-- **consequence 3 (`primary_targetIndices_idxWF`):** Every primary constructor's
`targetIndices` satisfy `Inductive.IdxWF` in `P.E[I.params ++ ordinaryTele]`. -/
theorem primary_targetIndices_idxWF (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length) :
    let I := blockOf P b syn bev
    I.IdxWF P.E (I.params ++ (I.ctors s c).ordinaryTele) s Level.param
      (fun p => .var ⟨p.val, by omega⟩) (I.ctors s c).targetIndices := by
  intro I
  let ev := bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))
  let Γ_full := bev.fe.paramsUp (b.types.length + syn.registry.length) ++ ev.Φ
  have hΓfull_wf : bev.fe.teleEnv[Γ_full] ⊢ ok := by
    have h := ev.ctxWF_prefix ev.nf (Nat.le_refl _)
    rw [teleTake_full] at h
    exact bev.fe.exp_to_tele_ctxWF h
  have hty_pi : bev.fe.teleEnv[.nil] ⊢
      Γ_full.pi ((famAxConst P.ζ syn.universes.length (b.types.length + syn.registry.length)
        (Fin.castAdd syn.registry.length s)).apps
        (Fin.append (paramVars bev.fe.np (Nat.le_add_right _ _)) ev.is)) : .sort ev.uTy :=
    bev.fe.exp_to_tele ev.ty_conv.right
  have ⟨uBody, hBody⟩ := pi_body_sort (Γ := .nil) hty_pi
  have hBody' : bev.fe.teleEnv[Γ_full] ⊢
      (famAxConst P.ζ syn.universes.length (b.types.length + syn.registry.length)
        (Fin.castAdd syn.registry.length s)).apps
        (Fin.append (paramVars bev.fe.np (Nat.le_add_right _ _)) ev.is) : .sort uBody := by
    simpa [Tele.nil_append] using hBody
  have ⟨hArgs_exp, _⟩ := famAx_apps_inv P.wf bev.fe hΓfull_wf
    (Fin.castAdd syn.registry.length s) (paramVars bev.fe.np (Nat.le_add_right _ _)) ev.is hBody'
  have hσ := (collapseSubst_wf P ev ev.nf (Nat.le_refl _)).2
  rw [teleTake_full] at hσ
  have hArgs_col : P.E[ordCtx P ev ev.nf (Nat.le_refl _)] ⊢
      (fun w => collapseExpr P ev ev.nf (Nat.le_refl _)
        (Fin.append (paramVars bev.fe.np (Nat.le_add_right _ _)) ev.is w)) ⊣
      (bev.fe.params ++ bev.fe.indices (Fin.castAdd syn.registry.length s)) := by
    intro w
    have hw := (axInst_sound (formerCollapseInst P bev.fe) (hArgs_exp w)).substitution hσ
    change P.E[ordCtx P ev ev.nf (Nat.le_refl _)] ⊢
      (axMap Sigs.Prefix.refl (collapseTerm P bev.fe)
        (Fin.append (paramVars bev.fe.np (Nat.le_add_right _ _)) ev.is w)).subst
        (collapseSubst P ev ev.nf (Nat.le_refl _)) :
      (axMap Sigs.Prefix.refl (collapseTerm P bev.fe)
        ((((bev.fe.params ++ bev.fe.indices (Fin.castAdd syn.registry.length s)).map
          (famAxPrefix P.ζ syn.universes.length (b.types.length + syn.registry.length))).get w).subst
          (Fin.append (paramVars bev.fe.np (Nat.le_add_right _ _)) ev.is))).subst
        (collapseSubst P ev ev.nf (Nat.le_refl _)) at hw
    have hctx_get : axMap Sigs.Prefix.refl (collapseTerm P bev.fe)
        (((bev.fe.params ++ bev.fe.indices (Fin.castAdd syn.registry.length s)).map
          (famAxPrefix P.ζ syn.universes.length (b.types.length + syn.registry.length))).get w) =
        (bev.fe.params ++ bev.fe.indices (Fin.castAdd syn.registry.length s)).get w := by
      rw [Ctx.get_map, axMap_of_prefix]
      exact (Expr.functor syn.universes.length _).map_id_apply P.ζ _
    rw [← axMap_subst, hctx_get] at hw
    simpa [collapseExpr, Expr.subst_subst] using hw
  have hfull_eq := ordCtx_full_eq P b syn bev s c
  have hfull_len : bev.fe.np + (ev.ordBefore ev.nf).length = bev.fe.np + ev.ordFields.length :=
    congrArg (bev.fe.np + ·) (congrArg List.length ev.ordBefore_full)
  rw [hfull_eq] at hArgs_col
  have hArgs_cast : P.E[I.params ++ (I.ctors s c).ordinaryTele] ⊢
      Fin.append (fun p : Fin bev.fe.np => Expr.var ⟨p.val, by dsimp only [blockSig]; omega⟩)
        (I.ctors s c).targetIndices ⊣
      (bev.fe.params ++ bev.fe.indices (Fin.castAdd syn.registry.length s)) := by
    have h1 := substWF_castEnd_right hfull_len hArgs_col
    rw [Tele.castEnd_castEnd, Tele.castEnd_rfl] at h1
    have hfun : (fun w => (collapseExpr P ev ev.nf (Nat.le_refl _)
        (Fin.append (paramVars bev.fe.np (Nat.le_add_right _ _)) ev.is w)).rename
        (Fin.cast hfull_len)) =
      Fin.append (fun p : Fin bev.fe.np => Expr.var ⟨p.val, by dsimp only [blockSig]; omega⟩)
        (I.ctors s c).targetIndices := by
      funext w
      cases w using Fin.addCases with
      | left p =>
        rw [Fin.append_left]
        change ((collapseSubst P ev ev.nf (Nat.le_refl _)) ⟨p.val, by omega⟩).rename (Fin.cast hfull_len) =
          Fin.append (fun p : Fin bev.fe.np => Expr.var ⟨p.val, by dsimp only [blockSig]; omega⟩)
            (I.ctors s c).targetIndices (Fin.castAdd _ p)
        rw [collapseSubst_param P ev ev.nf (Nat.le_refl _) p, Fin.append_left]
        rfl
      | right i =>
        simp only [Fin.append_right, I, blockOf]
        rfl
    rwa [hfun] at h1
  intro i
  have hi := hArgs_cast (Fin.natAdd bev.fe.np i)
  have hget : ((bev.fe.params ++ bev.fe.indices (Fin.castAdd syn.registry.length s)).get
      (Fin.natAdd bev.fe.np i)).subst
      (Fin.append (fun p : Fin bev.fe.np => Expr.var ⟨p.val, by dsimp only [blockSig]; omega⟩)
        (I.ctors s c).targetIndices) =
    I.indexType Level.param s (fun p => .var ⟨p.val, by omega⟩) (I.ctors s c).targetIndices i := by
    rw [ctx_get_append_subst]
    unfold Inductive.indexType
    simp only [I, blockOf, Expr.instL_param]
  simpa only [Fin.append_right, hget] using hi

/-! ### 7. Instance 3 (Primary): `primAxInst`, `primMap_defeq`, `primMap_typeEq`, `primMap_teleWF` -/

/-- Instance 3 (primary, `k = p`): translates `fe.pubEnv` into `DefeqNoRec P.E (blockOf P b syn bev)`
via `primTerm`. Does NOT require `InductiveBlockWF` (uses only `fe.params_wf` and `fe.indices_wf`). -/
def primAxInst (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn) :
    AxInst P.E (fun s : Fin b.types.length => bev.fe.teleTypes (Fin.castAdd syn.registry.length s))
      (P.E.snoc (.inductive (blockOf P b syn bev))) (Env.Prefix.step .refl) .noRec where
  term := primTerm P b syn bev
  term_instL s {_ _} ls ls' := by
    unfold primTerm
    rw [Ctx.lam_instL]
    simp only [Ctx.map_instL, Ctx.instL_instL]
    rfl
  term_typed s {ℓ} ls := by
    let I := blockOf P b syn bev
    have hraw := famIndTerm_noRec_typed (E₀ := P.E) (I := I)
      bev.fe.params_wf (fun s' => bev.fe.indices_wf (Fin.castAdd syn.registry.length s'))
      .nil s ls
    rw [famIndTerm_eq_primTerm P b syn bev s ls] at hraw
    have hwk0 : ∀ e : Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) ℓ 0,
        e.wkClosed (n := 0) = e := fun e => by
      rw [Expr.wkClosed_eq_rename]
      have hid : (Fin.elim0 : Ren 0 0) = Ren.id := funext fun v => v.elim0
      rw [hid, Expr.rename_id]
    rw [hwk0, hwk0] at hraw
    have hpre : (Env.Prefix.step (E₁ := P.E) (E₂ := P.E) (entry := .inductive I) .refl).sigs = .step .refl :=
      sigsPrefix_eq _ _
    rw [hpre]
    exact hraw
  base := fun {_} _ _ _ => trivial

theorem primMap_defeq (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {ℓ n : Nat} {Γ : Ctx (famAxSigs P.ζ syn.universes.length b.types.length) ℓ 0 n}
    {e₁ e₂ t : Expr (famAxSigs P.ζ syn.universes.length b.types.length) ℓ n}
    (h : bev.fe.pubEnv[Γ] ⊢ e₁ ≡ e₂ : t) :
    DefeqNoRec P.E (blockOf P b syn bev) (primMapCtx P b syn bev Γ)
      (primMap P b syn bev e₁) (primMap P b syn bev e₂) (primMap P b syn bev t) := by
  have h1 := axEnv_congr (fun s => bev.fe.A_conv (Fin.castAdd syn.registry.length s)) h
  have hs := axInst_sound (primAxInst P b syn bev) h1
  have hpre : (Env.Prefix.step (E₁ := P.E) (E₂ := P.E) (entry := .inductive (blockOf P b syn bev)) .refl).sigs =
      .step .refl :=
    sigsPrefix_eq _ _
  simpa only [primAxInst, hpre, primMap, primMapCtx] using hs

theorem primMap_typeEq (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {ℓ n : Nat} {Γ : Ctx (famAxSigs P.ζ syn.universes.length b.types.length) ℓ 0 n}
    {t₁ t₂ : Expr (famAxSigs P.ζ syn.universes.length b.types.length) ℓ n}
    (h : bev.fe.pubEnv[Γ] ⊢ t₁ ≡ t₂ typ) :
    TypeEqNoRec P.E (blockOf P b syn bev) (primMapCtx P b syn bev Γ)
      (primMap P b syn bev t₁) (primMap P b syn bev t₂) := by
  have h1 := axEnv_typeEq_congr (fun s => bev.fe.A_conv (Fin.castAdd syn.registry.length s)) h
  have hs := axInst_typeEq (primAxInst P b syn bev) h1
  have hpre : (Env.Prefix.step (E₁ := P.E) (E₂ := P.E) (entry := .inductive (blockOf P b syn bev)) .refl).sigs =
      .step .refl :=
    sigsPrefix_eq _ _
  simpa only [primAxInst, hpre, primMap, primMapCtx] using hs

theorem primMap_teleWF (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {ℓ a b' : Nat} {Q : Level ℓ → Prop}
    {Γ : Ctx (famAxSigs P.ζ syn.universes.length b.types.length) ℓ 0 a}
    {Δ : Ctx (famAxSigs P.ζ syn.universes.length b.types.length) ℓ a b'}
    (h : TeleWF bev.fe.pubEnv Q Γ Δ) :
    TeleWFNoRec P.E (blockOf P b syn bev) Q (primMapCtx P b syn bev Γ) (primMapCtx P b syn bev Δ) := by
  have h1 := axEnv_teleWF_congr (fun s => bev.fe.A_conv (Fin.castAdd syn.registry.length s)) h
  have hs := axInst_teleWF (primAxInst P b syn bev) h1
  have hpre : (Env.Prefix.step (E₁ := P.E) (E₂ := P.E) (entry := .inductive (blockOf P b syn bev)) .refl).sigs =
      .step .refl :=
    sigsPrefix_eq _ _
  simpa only [primAxInst, hpre, primMapCtx] using hs

end Model
