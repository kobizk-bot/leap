module

public import SessionTheory.Inductive.Slots
public import SessionTheory.Inductive.TeleApps
public import SessionTheory.Inductive.HeadSubst

@[expose] public section

/-!
# Judgments of a Stage Read in the Predecessor (L1)

A judgment of the extension `E₀.snoc (.inductive I)` at a rule set allowing only formation rules at the new
head reads, behind a slot context typing the slots of its formation instances, as a judgment of `E₀`.
-/

namespace Leap.SessionTheory

open Metalean Metalean.Checker.Value

variable {ζ₀ : Sigs} {ι : IndSig} {ℓ : Nat}

/-- The head specification of a slot's role in the extension. -/
def slotSpec (E₀ : Env ζ₀) (I : Inductive ζ₀ ι) : Slot ι ℓ → HeadSpec (ζ₀.snoc (.inductive ι)) ℓ
  | .fam s ls => indHeadSpec (E₀.snoc (.inductive I)) .here s ls
  | .ctor s c ls => canonCtorHeadSpec (E₀.snoc (.inductive I)) .here s c ls
  | .recr s ls l => recrHeadSpec (E₀.snoc (.inductive I)) .here s ls l

/-- A slot term typed in the slot context at the reading of its role's head type. -/
def SlotOK (E₀ : Env ζ₀) (I : Inductive ζ₀ ι) {N : Nat} (Ω : Ctx ζ₀ ℓ 0 N)
    (sl : Slot ι ℓ → Expr ζ₀ ℓ N) (x : Slot ι ℓ) : Prop :=
  E₀[Ω ++ slotInterpCtx Level.param sl (slotSpec E₀ I x).tele] ⊢ ok ∧
  E₀[Ω ++ slotInterpCtx Level.param sl (slotSpec E₀ I x).tele] ⊢
    slotInterp Level.param sl (slotSpec E₀ I x).ret typ ∧
  E₀[Ω] ⊢ sl x : (slotInterpCtx Level.param sl (slotSpec E₀ I x).tele).pi
    (slotInterp Level.param sl (slotSpec E₀ I x).ret)

/-- A slot whose formation rule the rule set allows at the new head. -/
def Permitted (K : HeadRuleSet (ζ₀.snoc (.inductive ι))) (I : Inductive ζ₀ ι) : Slot ι ℓ → Prop
  | .fam _ _ => K.allow .here .indDF
  | .ctor _ _ _ => K.allow .here .ctorDF
  | .recr _ ls l => K.allow .here .recrDF ∧ I.RecAllowed ls l

/-- The reading of a judgment behind any slot context that types the slots of `S`. -/
def SlotsBody (E₀ : Env ζ₀) (I : Inductive ζ₀ ι) (S : Finset (Slot ι ℓ)) {n : Nat}
    (Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n) (e₁ e₂ t : Expr (ζ₀.snoc (.inductive ι)) ℓ n) : Prop :=
  ∀ {N : Nat} (Ω : Ctx ζ₀ ℓ 0 N) (sl : Slot ι ℓ → Expr ζ₀ ℓ N),
    E₀[Ω ++ slotInterpCtx Level.param sl Γ] ⊢ ok → (∀ x ∈ S, SlotOK E₀ I Ω sl x) →
    E₀[Ω ++ slotInterpCtx Level.param sl Γ] ⊢ slotInterp Level.param sl e₁ ≡ slotInterp Level.param sl e₂ :
      slotInterp Level.param sl t

theorem SlotsBody.mono {E₀ : Env ζ₀} {I : Inductive ζ₀ ι} {S S' : Finset (Slot ι ℓ)} {n : Nat}
    {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n} {e₁ e₂ t : Expr (ζ₀.snoc (.inductive ι)) ℓ n}
    (hS : S ⊆ S') (h : SlotsBody E₀ I S Γ e₁ e₂ t) : SlotsBody E₀ I S' Γ e₁ e₂ t :=
  fun Ω sl hΓ hsl => h Ω sl hΓ fun x hx => hsl x (hS hx)

/-- A judgment of the extension with a finite set of permitted slots behind which it reads in `E₀`. -/
def SlotsSound (E₀ : Env ζ₀) (I : Inductive ζ₀ ι) (K : HeadRuleSet (ζ₀.snoc (.inductive ι))) {n : Nat}
    (Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n) (e₁ e₂ t : Expr (ζ₀.snoc (.inductive ι)) ℓ n) : Prop :=
  ∃ S : Finset (Slot ι ℓ), (∀ x ∈ S, Permitted K I x) ∧ SlotsBody E₀ I S Γ e₁ e₂ t

open Classical in
theorem slotsSound_family {E₀ : Env ζ₀} {I : Inductive ζ₀ ι} {K : HeadRuleSet (ζ₀.snoc (.inductive ι))}
    {α : Type} [Finite α] {n : Nat} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
    {e₁ e₂ t : α → Expr (ζ₀.snoc (.inductive ι)) ℓ n}
    (h : ∀ a, SlotsSound E₀ I K Γ (e₁ a) (e₂ a) (t a)) :
    ∃ S : Finset (Slot ι ℓ), (∀ x ∈ S, Permitted K I x) ∧ ∀ a, SlotsBody E₀ I S Γ (e₁ a) (e₂ a) (t a) := by
  have := Fintype.ofFinite α
  choose S hP hB using h
  refine ⟨Finset.univ.biUnion S, fun x hx => ?_, fun a => SlotsBody.mono ?_ (hB a)⟩
  · obtain ⟨a, -, ha⟩ := Finset.mem_biUnion.mp hx
    exact hP a x ha
  · exact Finset.subset_biUnion_of_mem S (Finset.mem_univ a)

variable {N : Nat} (sl : Slot ι ℓ → Expr ζ₀ ℓ N)

private theorem slotInterp_var {n : Nat} (v : Var n) :
    slotInterp Level.param sl (.var v) = .var (Fin.natAdd N v) := rfl
theorem slotInterp_sort {n : Nat} (u : Level ℓ) :
    slotInterp Level.param sl (.sort u : Expr (ζ₀.snoc (.inductive ι)) ℓ n) = .sort u :=
  congrArg Expr.sort (Level.inst_id u)
private theorem slotInterp_const_there {kind : ConstKind} {nlevels n : Nat}
    (η₀ : Head ζ₀ (.const kind nlevels)) (ls : Fin nlevels → Level ℓ) :
    slotInterp Level.param sl (.const (.there η₀) ls : Expr (ζ₀.snoc (.inductive ι)) ℓ n) =
      .const η₀ ls :=
  congrArg (Expr.const η₀) (funext fun i => Level.inst_id (ls i))
private theorem slotInterp_ind_there {ι' : IndSig} {n : Nat} (η₀ : Head ζ₀ (.inductive ι'))
    (s : Fin ι'.nsorts) (ls : Fin ι'.nlevels → Level ℓ)
    (ps : Fin ι'.nparams → Expr (ζ₀.snoc (.inductive ι)) ℓ n)
    (is : Fin (ι'.nindices s) → Expr (ζ₀.snoc (.inductive ι)) ℓ n) :
    slotInterp Level.param sl (.ind (.there η₀) s ls ps is) =
      .ind η₀ s ls (fun p => slotInterp Level.param sl (ps p)) (fun i => slotInterp Level.param sl (is i)) :=
  congrArg (fun u => Expr.ind η₀ s u _ _) (funext fun i => Level.inst_id (ls i))
private theorem slotInterp_ctor_there {ι' : IndSig} {n : Nat} (η₀ : Head ζ₀ (.inductive ι'))
    (s : Fin ι'.nsorts) (c : Fin (ι'.nctors s)) (ls : Fin ι'.nlevels → Level ℓ)
    (ps : Fin ι'.nparams → Expr (ζ₀.snoc (.inductive ι)) ℓ n)
    (fds : Fin (ι'.ctors s c).nfields → Expr (ζ₀.snoc (.inductive ι)) ℓ n)
    (recFds : Fin (ι'.ctors s c).nrecFields → Expr (ζ₀.snoc (.inductive ι)) ℓ n) :
    slotInterp Level.param sl (.ctor (.there η₀) s c ls ps fds recFds) =
      .ctor η₀ s c ls (fun p => slotInterp Level.param sl (ps p))
        (fun f => slotInterp Level.param sl (fds f)) (fun r => slotInterp Level.param sl (recFds r)) :=
  congrArg (fun u => Expr.ctor η₀ s c u _ _ _) (funext fun i => Level.inst_id (ls i))
private theorem slotInterp_recr_here {n : Nat} (s : ι.SortIdx) (ls : Fin ι.nlevels → Level ℓ) (l : Level ℓ)
    (ps : Fin ι.nparams → Expr (ζ₀.snoc (.inductive ι)) ℓ n)
    (ms : ι.SortIdx → Expr (ζ₀.snoc (.inductive ι)) ℓ n)
    (mins : (t : ι.SortIdx) → Fin (ι.allNctors t) → Expr (ζ₀.snoc (.inductive ι)) ℓ n)
    (is : Fin (ι.allNindices s) → Expr (ζ₀.snoc (.inductive ι)) ℓ n)
    (maj : Expr (ζ₀.snoc (.inductive ι)) ℓ n) :
    slotInterp Level.param sl (.recr .here s ls l ps ms mins is maj) =
      ((sl (.recr s ls l)).wkN n).apps
        (Inductive.recrSubst (fun p => slotInterp Level.param sl (ps p)) (fun t => slotInterp Level.param sl (ms t))
          (fun t c => slotInterp Level.param sl (mins t c)) (fun i => slotInterp Level.param sl (is i))
          (slotInterp Level.param sl maj)) :=
  congrArg₂ (fun u v => ((sl (.recr s u v)).wkN n).apps _)
    (funext fun i => Level.inst_id (ls i)) (Level.inst_id l)
private theorem slotInterp_recr_there {ι' : IndSig} {n : Nat} (η₀ : Head ζ₀ (.inductive ι'))
    (s : ι'.SortIdx) (ls : Fin ι'.nlevels → Level ℓ) (l : Level ℓ)
    (ps : Fin ι'.nparams → Expr (ζ₀.snoc (.inductive ι)) ℓ n)
    (ms : ι'.SortIdx → Expr (ζ₀.snoc (.inductive ι)) ℓ n)
    (mins : (t : ι'.SortIdx) → Fin (ι'.allNctors t) → Expr (ζ₀.snoc (.inductive ι)) ℓ n)
    (is : Fin (ι'.allNindices s) → Expr (ζ₀.snoc (.inductive ι)) ℓ n)
    (maj : Expr (ζ₀.snoc (.inductive ι)) ℓ n) :
    slotInterp Level.param sl (.recr (.there η₀) s ls l ps ms mins is maj) =
      .recr η₀ s ls l (fun p => slotInterp Level.param sl (ps p))
        (fun t => slotInterp Level.param sl (ms t)) (fun t c => slotInterp Level.param sl (mins t c))
        (fun i => slotInterp Level.param sl (is i)) (slotInterp Level.param sl maj) :=
  congrArg₂ (fun u v => Expr.recr η₀ s u v _ _ _ _ _)
    (funext fun i => Level.inst_id (ls i)) (Level.inst_id l)
private theorem slotInterp_quot_there {n : Nat} (η₀ : Head ζ₀ .quot) (l : Level ℓ)
    (α r : Expr (ζ₀.snoc (.inductive ι)) ℓ n) :
    slotInterp Level.param sl (.quot (.there η₀) l α r) =
      .quot η₀ l (slotInterp Level.param sl α) (slotInterp Level.param sl r) :=
  congrArg (fun v => Expr.quot η₀ v _ _) (Level.inst_id l)
private theorem slotInterp_quotMk_there {n : Nat} (η₀ : Head ζ₀ .quot) (l : Level ℓ)
    (α r a : Expr (ζ₀.snoc (.inductive ι)) ℓ n) :
    slotInterp Level.param sl (.quotMk (.there η₀) l α r a) =
      .quotMk η₀ l (slotInterp Level.param sl α) (slotInterp Level.param sl r)
        (slotInterp Level.param sl a) :=
  congrArg (fun v => Expr.quotMk η₀ v _ _ _) (Level.inst_id l)
private theorem slotInterp_quotLift_there {n : Nat} (η₀ : Head ζ₀ .quot) (l₁ l₂ : Level ℓ)
    (α r β f h a : Expr (ζ₀.snoc (.inductive ι)) ℓ n) :
    slotInterp Level.param sl (.quotLift (.there η₀) l₁ l₂ α r β f h a) =
      .quotLift η₀ l₁ l₂ (slotInterp Level.param sl α) (slotInterp Level.param sl r)
        (slotInterp Level.param sl β) (slotInterp Level.param sl f) (slotInterp Level.param sl h)
        (slotInterp Level.param sl a) :=
  congrArg₂ (fun v₁ v₂ => Expr.quotLift η₀ v₁ v₂ _ _ _ _ _ _) (Level.inst_id l₁) (Level.inst_id l₂)
private theorem slotInterp_quotInd_there {n : Nat} (η₀ : Head ζ₀ .quot) (l : Level ℓ)
    (α r β f a : Expr (ζ₀.snoc (.inductive ι)) ℓ n) :
    slotInterp Level.param sl (.quotInd (.there η₀) l α r β f a) =
      .quotInd η₀ l (slotInterp Level.param sl α) (slotInterp Level.param sl r)
        (slotInterp Level.param sl β) (slotInterp Level.param sl f) (slotInterp Level.param sl a) :=
  congrArg (fun v => Expr.quotInd η₀ v _ _ _ _ _) (Level.inst_id l)
private theorem slotInterp_app {n : Nat} (f a : Expr (ζ₀.snoc (.inductive ι)) ℓ n) :
    slotInterp Level.param sl (.app f a) = .app (slotInterp Level.param sl f) (slotInterp Level.param sl a) := rfl
private theorem slotInterp_lamE {n : Nat} (t : Expr (ζ₀.snoc (.inductive ι)) ℓ n)
    (b : Expr (ζ₀.snoc (.inductive ι)) ℓ (n + 1)) :
    slotInterp Level.param sl (.lam t b) = .lam (slotInterp Level.param sl t) (slotInterp Level.param sl b) := rfl
private theorem slotInterp_forallE {n : Nat} (t : Expr (ζ₀.snoc (.inductive ι)) ℓ n)
    (b : Expr (ζ₀.snoc (.inductive ι)) ℓ (n + 1)) :
    slotInterp Level.param sl (.forallE t b) = .forallE (slotInterp Level.param sl t) (slotInterp Level.param sl b) := rfl

theorem slotSubst_inst {n : Nat} (a : Expr (ζ₀.snoc (.inductive ι)) ℓ n) :
    slotSubst Level.param sl (Subst.id.extend a) = Subst.id.extend (slotInterp Level.param sl a) := by
  funext v
  by_cases h : v.val < N + n
  · have hv : v = Fin.castSucc ⟨v.val, h⟩ := Fin.ext rfl
    rw [hv, Subst.extend_castSucc]
    simp only [slotSubst, Fin.val_castSucc]
    split
    · rfl
    · rename_i h'
      rw [show (⟨v.val - N, by omega⟩ : Fin (n + 1)) = Fin.castSucc ⟨v.val - N, by omega⟩ from Fin.ext rfl,
        Subst.extend_castSucc]
      simp only [Subst.id, slotInterp_var]
      congr 1
      apply Fin.ext
      simp
      omega
  · have hv : v = Fin.last (N + n) := Fin.ext (by simp; omega)
    rw [hv, Subst.extend_last]
    simp only [slotSubst, Fin.val_last]
    rw [dite_eq_right_of_eq_false (by simp), show (⟨N + n - N, by omega⟩ : Fin (n + 1)) = Fin.last n from Fin.ext (by simp),
      Subst.extend_last]

theorem slotInterp_inst {n : Nat} (e' : Expr (ζ₀.snoc (.inductive ι)) ℓ (n + 1))
    (a : Expr (ζ₀.snoc (.inductive ι)) ℓ n) :
    slotInterp Level.param sl (e'.inst a) = (slotInterp Level.param sl e').inst (slotInterp Level.param sl a) := by
  rw [Expr.inst, slotInterp_subst, slotSubst_inst]
  rfl

theorem slotSubst_eq_extSubst {k n : Nat} (xs : Subst (ζ₀.snoc (.inductive ι)) ℓ k n) :
    slotSubst Level.param sl xs = extSubst (fun q => slotInterp Level.param sl (xs q)) := rfl

/-- A slot term applied to the readings of a node's arguments that are pairwise convertible at the slot's
telescope entries. -/
theorem slot_apps_congr {E₀ : Env ζ₀} {I : Inductive ζ₀ ι} {n : Nat} (Ω : Ctx ζ₀ ℓ 0 N)
    {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n} (hΓ : E₀[Ω ++ slotInterpCtx Level.param sl Γ] ⊢ ok)
    {x : Slot ι ℓ} (hx : SlotOK E₀ I Ω sl x)
    {xs₁ xs₂ P : Fin (slotSpec E₀ I x).arity → Expr (ζ₀.snoc (.inductive ι)) ℓ n}
    (hP : ∀ q, ((slotSpec E₀ I x).tele.get q).subst xs₁ = P q)
    (h : ∀ q, E₀[Ω ++ slotInterpCtx Level.param sl Γ] ⊢ slotInterp Level.param sl (xs₁ q) ≡
      slotInterp Level.param sl (xs₂ q) : slotInterp Level.param sl (P q)) :
    E₀[Ω ++ slotInterpCtx Level.param sl Γ] ⊢ ((sl x).wkN n).apps (fun q => slotInterp Level.param sl (xs₁ q)) ≡
      ((sl x).wkN n).apps (fun q => slotInterp Level.param sl (xs₂ q)) :
        slotInterp Level.param sl ((slotSpec E₀ I x).ret.subst xs₁) := by
  rw [slotInterp_subst, slotSubst_eq_extSubst]
  refine tele_apps_congr Ω (slotInterpCtx Level.param sl Γ) hΓ hx.1 hx.2.1 hx.2.2 fun q => ?_
  rw [slotInterpCtx_get]
  have hq := h q
  rwa [← hP, slotInterp_subst, slotSubst_eq_extSubst] at hq

/-- An older expression substituted by the extension's terms reads as the expression substituted by their
readings. -/
theorem slotInterp_map_subst {m n : Nat} (Y : Expr ζ₀ ℓ m) (σ : Subst (ζ₀.snoc (.inductive ι)) ℓ m n) :
    slotInterp Level.param sl ((Y.map (.step .refl)).subst σ) =
      Y.subst (fun v => slotInterp Level.param sl (σ v)) := by
  rw [slotInterp_subst, slotInterp_map, Expr.instL_param, Expr.rename_subst]
  congr 1
  funext v
  exact slotSubst_natAdd _ _ σ v

@[simp] theorem fun_instL_param {k : Nat} (us : Fin k → Level ℓ) : us{(Level.param : Param ℓ → Level ℓ)} = us :=
  funext fun i => Level.inst_id (us i)

theorem append_slotInterp {a b n : Nat} (xs : Fin a → Expr (ζ₀.snoc (.inductive ι)) ℓ n)
    (ys : Fin b → Expr (ζ₀.snoc (.inductive ι)) ℓ n) :
    Fin.append (fun q => slotInterp Level.param sl (xs q)) (fun q => slotInterp Level.param sl (ys q)) =
      fun q => slotInterp Level.param sl (Fin.append xs ys q) := by
  funext q
  refine Fin.addCases (fun i => ?_) (fun j => ?_) q <;> simp

theorem slotSpec_fam_get_subst (E₀ : Env ζ₀) (I : Inductive ζ₀ ι) (s : Fin ι.nsorts)
    (ls : Fin ι.nlevels → Level ℓ) {n : Nat} (ps : Fin ι.nparams → Expr (ζ₀.snoc (.inductive ι)) ℓ n)
    (is : Fin (ι.nindices s) → Expr (ζ₀.snoc (.inductive ι)) ℓ n) (q : Fin (slotSpec E₀ I (.fam s ls)).arity) :
    (((slotSpec E₀ I (.fam s ls)).tele.get q).subst (Fin.append ps is)) =
      Fin.append (fun p => (I.map (.step .refl)).paramType ls ps p)
        (fun i => (I.map (.step .refl)).indexType ls s ps is i) q :=
  indHeadSpec_get_subst _ _ s ls ps is q

theorem slotInterp_ind_here {n : Nat} (s : Fin ι.nsorts) (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr (ζ₀.snoc (.inductive ι)) ℓ n) (is : Fin (ι.nindices s) → Expr (ζ₀.snoc (.inductive ι)) ℓ n) :
    slotInterp Level.param sl (.ind .here s ls ps is) =
      ((sl (.fam s ls)).wkN n).apps (fun q => slotInterp Level.param sl (Fin.append ps is q)) := by
  change ((sl (.fam s ls{Level.param})).wkN n).apps
      (Fin.append (fun p => slotInterp Level.param sl (ps p)) (fun i => slotInterp Level.param sl (is i))) = _
  rw [fun_instL_param, append_slotInterp]

theorem slotSpec_ctor_get_subst (E₀ : Env ζ₀) (I : Inductive ζ₀ ι) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (ls : Fin ι.nlevels → Level ℓ) {n : Nat} (ps : Fin ι.nparams → Expr (ζ₀.snoc (.inductive ι)) ℓ n)
    (fds : Fin (ι.ctors s c).nfields → Expr (ζ₀.snoc (.inductive ι)) ℓ n)
    (recFds : Fin (ι.ctors s c).nrecFields → Expr (ζ₀.snoc (.inductive ι)) ℓ n)
    (q : Fin (slotSpec E₀ I (.ctor s c ls)).arity) :
    (((slotSpec E₀ I (.ctor s c ls)).tele.get q).subst (Fin.append ps (Fin.append fds recFds))) =
      Fin.append (fun p => (I.map (.step .refl)).paramType ls ps p)
        (Fin.append
          (fun f => (((I.map (.step .refl)).ctors s c).ordinary f).type{ls}.subst
            (Fin.append ps fun previous : Fin f.val => fds (previous.castLE f.isLt.le)))
          (fun r => (((I.map (.step .refl)).ctors s c).recursive r).instantiatedType (I.map (.step .refl)) .here ls
            ps (Fin.append ps fds))) q :=
  canonCtorHeadSpec_get_subst _ _ s c ls ps fds recFds q

theorem slotSpec_ctor_ret_subst (E₀ : Env ζ₀) (I : Inductive ζ₀ ι) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (ls : Fin ι.nlevels → Level ℓ) {n : Nat} (ps : Fin ι.nparams → Expr (ζ₀.snoc (.inductive ι)) ℓ n)
    (fds : Fin (ι.ctors s c).nfields → Expr (ζ₀.snoc (.inductive ι)) ℓ n)
    (recFds : Fin (ι.ctors s c).nrecFields → Expr (ζ₀.snoc (.inductive ι)) ℓ n) :
    Expr.subst (m := (slotSpec E₀ I (.ctor s c ls)).arity) (Fin.append ps (Fin.append fds recFds))
        (slotSpec E₀ I (.ctor s c ls)).ret =
      .ind .here s ls ps fun i => ((I.map (.step .refl)).ctors s c).targetIndex ls ps fds i :=
  canonCtorHeadSpec_ret_subst _ _ s c ls ps fds recFds

theorem slotInterp_ctor_here {n : Nat} (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr (ζ₀.snoc (.inductive ι)) ℓ n)
    (fds : Fin (ι.ctors s c).nfields → Expr (ζ₀.snoc (.inductive ι)) ℓ n)
    (recFds : Fin (ι.ctors s c).nrecFields → Expr (ζ₀.snoc (.inductive ι)) ℓ n) :
    slotInterp Level.param sl (.ctor .here s c ls ps fds recFds) =
      ((sl (.ctor s c ls)).wkN n).apps (fun q => slotInterp Level.param sl (Fin.append ps (Fin.append fds recFds) q)) := by
  change ((sl (.ctor s c ls{Level.param})).wkN n).apps
      (Fin.append (fun p => slotInterp Level.param sl (ps p))
        (Fin.append (fun f => slotInterp Level.param sl (fds f)) (fun r => slotInterp Level.param sl (recFds r)))) = _
  rw [fun_instL_param, append_slotInterp, append_slotInterp]

theorem slotInterp_apps {n k : Nat} (f : Expr (ζ₀.snoc (.inductive ι)) ℓ n)
    (args : Fin k → Expr (ζ₀.snoc (.inductive ι)) ℓ n) :
    slotInterp Level.param sl (f.apps args) =
      (slotInterp Level.param sl f).apps fun i => slotInterp Level.param sl (args i) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Expr.apps_last, Expr.apps_last, slotInterp_app, ih]

theorem slotInterp_motiveResult {n k : Nat} (m : Expr (ζ₀.snoc (.inductive ι)) ℓ n)
    (is : Fin k → Expr (ζ₀.snoc (.inductive ι)) ℓ n) (maj : Expr (ζ₀.snoc (.inductive ι)) ℓ n) :
    slotInterp Level.param sl (Inductive.motiveResult m is maj) =
      Inductive.motiveResult (slotInterp Level.param sl m) (fun i => slotInterp Level.param sl (is i))
        (slotInterp Level.param sl maj) := by
  rw [Inductive.motiveResult, Inductive.motiveResult, slotInterp_app, slotInterp_apps]

section OlderHeads

variable {ι' : IndSig} (B : Inductive ζ₀ ι') (ls : Fin ι'.nlevels → Level ℓ) {n : Nat}
  (ps : Fin ι'.nparams → Expr (ζ₀.snoc (.inductive ι)) ℓ n)

theorem slotInterp_paramType (p : Fin ι'.nparams) :
    slotInterp Level.param sl ((B.map (.step .refl)).paramType ls ps p) =
      B.paramType ls (fun q => slotInterp Level.param sl (ps q)) p := by
  have h : (B.map (.step .refl)).paramType ls ps p =
      ((B.paramType ls (fun q => (Expr.var q : Expr ζ₀ ℓ ι'.nparams)) p).map (.step .refl)).subst ps := by
    rw [Inductive.paramType_map, Inductive.paramType_subst]
    rfl
  rw [h, slotInterp_map_subst, Inductive.paramType_subst]
  rfl

theorem slotInterp_indexType (s : Fin ι'.nsorts) (is : Fin (ι'.nindices s) → Expr (ζ₀.snoc (.inductive ι)) ℓ n)
    (i : Fin (ι'.nindices s)) :
    slotInterp Level.param sl ((B.map (.step .refl)).indexType ls s ps is i) =
      B.indexType ls s (fun q => slotInterp Level.param sl (ps q)) (fun j => slotInterp Level.param sl (is j)) i := by
  have h : (B.map (.step .refl)).indexType ls s ps is i =
      ((B.indexType ls s (fun q => (Expr.var (Fin.castAdd _ q) : Expr ζ₀ ℓ (ι'.nparams + ι'.nindices s)))
        (fun j => .var (Fin.natAdd _ j)) i).map (.step .refl)).subst (Fin.append ps is) := by
    rw [Inductive.indexType_map, Inductive.indexType_subst]
    simp
  rw [h, slotInterp_map_subst, Inductive.indexType_subst]
  simp

variable (s : Fin ι'.nsorts) (c : Fin (ι'.nctors s)) (fds : Fin (ι'.ctors s c).nfields → Expr (ζ₀.snoc (.inductive ι)) ℓ n)

/-- The variables of a constructor's parameters and fields, in that order. -/
def ctorVars : Fin ι'.nparams → Expr ζ₀ ℓ (ι'.nparams + (ι'.ctors s c).nfields) := fun q => .var (Fin.castAdd _ q)

/-- The variables of a constructor's fields, after its parameters. -/
def fieldVars : Fin (ι'.ctors s c).nfields → Expr ζ₀ ℓ (ι'.nparams + (ι'.ctors s c).nfields) :=
  fun j => .var (Fin.natAdd _ j)

theorem slotInterp_ordinaryFieldExpr (f : Fin (ι'.ctors s c).nfields) :
    slotInterp Level.param sl (((B.map (.step .refl)).ctors s c).ordinaryFieldExpr ls ps fds f) =
      (B.ctors s c).ordinaryFieldExpr ls (fun q => slotInterp Level.param sl (ps q))
        (fun q => slotInterp Level.param sl (fds q)) f := by
  have h : ((B.map (.step .refl)).ctors s c).ordinaryFieldExpr ls ps fds f =
      (((B.ctors s c).ordinaryFieldExpr ls (ctorVars s c) (fieldVars s c) f).map (.step .refl)).subst
        (Fin.append ps fds) := by
    rw [Ctor.ordinaryFieldExpr_map, Ctor.ordinaryFieldExpr_subst]
    simp [ctorVars, fieldVars, Inductive.map]
  rw [h, slotInterp_map_subst, Ctor.ordinaryFieldExpr_subst]
  simp [ctorVars, fieldVars]

theorem slotInterp_recursiveFieldExpr (η₀ : Head ζ₀ (.inductive ι')) (f : Fin (ι'.ctors s c).nrecFields) :
    slotInterp Level.param sl
        (((B.map (.step .refl)).ctors s c).recursiveFieldExpr (B.map (.step .refl)) (.there η₀) ls ps fds f) =
      (B.ctors s c).recursiveFieldExpr B η₀ ls (fun q => slotInterp Level.param sl (ps q))
        (fun q => slotInterp Level.param sl (fds q)) f := by
  have h : ((B.map (.step .refl)).ctors s c).recursiveFieldExpr (B.map (.step .refl)) (.there η₀) ls ps fds f =
      (((B.ctors s c).recursiveFieldExpr B η₀ ls (ctorVars s c) (fieldVars s c) f).map (.step .refl)).subst
        (Fin.append ps fds) := by
    rw [Ctor.recursiveFieldExpr_map, Ctor.recursiveFieldExpr_subst]
    simp [ctorVars, fieldVars, Inductive.map]
    rfl
  rw [h, slotInterp_map_subst, Ctor.recursiveFieldExpr_subst]
  simp [ctorVars, fieldVars]

theorem slotInterp_targetIndex (i : Fin (ι'.nindices s)) :
    slotInterp Level.param sl (((B.map (.step .refl)).ctors s c).targetIndex ls ps fds i) =
      (B.ctors s c).targetIndex ls (fun q => slotInterp Level.param sl (ps q))
        (fun q => slotInterp Level.param sl (fds q)) i := by
  have h : ((B.map (.step .refl)).ctors s c).targetIndex ls ps fds i =
      (((B.ctors s c).targetIndex ls (ctorVars s c) (fieldVars s c) i).map (.step .refl)).subst
        (Fin.append ps fds) := by
    rw [Ctor.targetIndex_map, Ctor.targetIndex_subst]
    simp [ctorVars, fieldVars, Inductive.map]
  rw [h, slotInterp_map_subst, Ctor.targetIndex_subst]
  simp [ctorVars, fieldVars]

theorem IsStructure.unmap {s : Fin ι'.nsorts} {c : Fin (ι'.nctors s)}
    (h : (B.map (.step .refl : ζ₀ ⟶ ζ₀.snoc (.inductive ι))).IsStructure s c) : B.IsStructure s c :=
  ⟨h.ctor_unique, h.no_nested, h.no_indices, h.no_recursive, h.projectable⟩

theorem slotInterp_rebuildTerm {I₁ : Inductive (ζ₀.snoc (.inductive ι)) ι'} (hI : I₁ = B.map (.step .refl))
    {s : Fin ι'.nsorts} {c : Fin (ι'.nctors s)} (h : I₁.IsStructure s c) (η₀ : Head ζ₀ (.inductive ι'))
    (maj : Expr (ζ₀.snoc (.inductive ι)) ℓ n) :
    slotInterp Level.param sl (h.rebuildTerm (.there η₀) ls ps maj) =
      (IsStructure.unmap B (hI ▸ h)).rebuildTerm η₀ ls (fun q => slotInterp Level.param sl (ps q))
        (slotInterp Level.param sl maj) := by
  subst hI
  have h₀ := IsStructure.unmap B h
  have key : h.rebuildTerm (.there η₀) ls ps maj =
      ((h₀.rebuildTerm η₀ ls (fun q => (.var q.castSucc : Expr ζ₀ ℓ (ι'.nparams + 1))) (.var (Fin.last _))).map
        (.step .refl)).subst (Fin.snoc ps maj) := by
    rw [Inductive.IsStructure.rebuildTerm_map, Inductive.IsStructure.rebuildTerm_subst]
    simp only [Expr.map.var, Expr.subst_var, Fin.snoc_castSucc, Fin.snoc_last]
    rfl
  rw [key, slotInterp_map_subst, Inductive.IsStructure.rebuildTerm_subst]
  simp only [Expr.subst_var, Fin.snoc_castSucc, Fin.snoc_last]

section Iota

/-- A recursor-shaped instance's parameters, motives and minors, then its fields and recursive fields, as one
substitution; the index and major binders of the sort `t` are unused. -/
def argSubst {ζ : Sigs} (t : ι'.SortIdx) {nf nr : Nat} (ps : Fin ι'.nparams → Expr ζ ℓ n)
    (ms : ι'.SortIdx → Expr ζ ℓ n) (mins : (u : ι'.SortIdx) → Fin (ι'.allNctors u) → Expr ζ ℓ n)
    (fds : Fin nf → Expr ζ ℓ n) (recFds : Fin nr → Expr ζ ℓ n) : Subst ζ ℓ (ι'.recrEnd t + nf + nr) n :=
  Fin.append (Fin.append (Inductive.recrSubst (s := t) ps ms mins (fun _ => .sort .zero) (.sort .zero)) fds) recFds

/-- The position of a recursor's parameter binder. -/
def recrParamIdx (t : ι'.SortIdx) (p : Fin ι'.nparams) : Fin (ι'.recrEnd t) := (IndSig.RecrBinder.param p).resolve

/-- The position of a recursor's motive binder. -/
def recrMotiveIdx (t : ι'.SortIdx) (u : ι'.SortIdx) : Fin (ι'.recrEnd t) := (IndSig.RecrBinder.motive u).resolve

/-- The position of a recursor's minor binder. -/
def recrCaseIdx (t : ι'.SortIdx) (u : ι'.SortIdx) (c' : Fin (ι'.allNctors u)) : Fin (ι'.recrEnd t) :=
  (IndSig.RecrBinder.case u c').resolve

section ArgSubst

variable {ζ : Sigs} {t : ι'.SortIdx} {nf nr : Nat} (ps : Fin ι'.nparams → Expr ζ ℓ n) (ms : ι'.SortIdx → Expr ζ ℓ n)
  (mins : (u : ι'.SortIdx) → Fin (ι'.allNctors u) → Expr ζ ℓ n) (fds : Fin nf → Expr ζ ℓ n)
  (recFds : Fin nr → Expr ζ ℓ n)

@[simp] theorem argSubst_param (p : Fin ι'.nparams) :
    argSubst t ps ms mins fds recFds (Fin.castAdd _ (Fin.castAdd _ (recrParamIdx t p))) = ps p := by
  rw [argSubst, Fin.append_left, Fin.append_left, recrParamIdx, Inductive.recrSubst_param]

@[simp] theorem argSubst_motive (u : ι'.SortIdx) :
    argSubst t ps ms mins fds recFds (Fin.castAdd _ (Fin.castAdd _ (recrMotiveIdx t u))) = ms u := by
  rw [argSubst, Fin.append_left, Fin.append_left, recrMotiveIdx, Inductive.recrSubst_motive]

@[simp] theorem argSubst_case (u : ι'.SortIdx) (c' : Fin (ι'.allNctors u)) :
    argSubst t ps ms mins fds recFds (Fin.castAdd _ (Fin.castAdd _ (recrCaseIdx t u c'))) = mins u c' := by
  rw [argSubst, Fin.append_left, Fin.append_left, recrCaseIdx, Inductive.recrSubst_case]

@[simp] theorem argSubst_field (f : Fin nf) :
    argSubst t ps ms mins fds recFds (Fin.castAdd _ (Fin.natAdd _ f)) = fds f := by
  rw [argSubst, Fin.append_left, Fin.append_right]

@[simp] theorem argSubst_recField (r : Fin nr) : argSubst t ps ms mins fds recFds (Fin.natAdd _ r) = recFds r := by
  rw [argSubst, Fin.append_right]

end ArgSubst

/-- The generic parameters of a recursor-shaped instance, as variables. -/
def argPs (t : ι'.SortIdx) (nf nr : Nat) : Fin ι'.nparams → Expr ζ₀ ℓ (ι'.recrEnd t + nf + nr) :=
  fun p => .var (Fin.castAdd _ (Fin.castAdd _ (recrParamIdx t p)))

/-- The generic motives of a recursor-shaped instance, as variables. -/
def argMs (t : ι'.SortIdx) (nf nr : Nat) : ι'.SortIdx → Expr ζ₀ ℓ (ι'.recrEnd t + nf + nr) :=
  fun u => .var (Fin.castAdd _ (Fin.castAdd _ (recrMotiveIdx t u)))

/-- The generic minors of a recursor-shaped instance, as variables. -/
def argMins (t : ι'.SortIdx) (nf nr : Nat) :
    (u : ι'.SortIdx) → Fin (ι'.allNctors u) → Expr ζ₀ ℓ (ι'.recrEnd t + nf + nr) :=
  fun u c' => .var (Fin.castAdd _ (Fin.castAdd _ (recrCaseIdx t u c')))

/-- The generic fields of a recursor-shaped instance, as variables. -/
def argFds (t : ι'.SortIdx) (nf nr : Nat) : Fin nf → Expr ζ₀ ℓ (ι'.recrEnd t + nf + nr) :=
  fun f => .var (Fin.castAdd _ (Fin.natAdd _ f))

/-- The generic recursive fields of a recursor-shaped instance, as variables. -/
def argRecFds (t : ι'.SortIdx) (nf nr : Nat) : Fin nr → Expr ζ₀ ℓ (ι'.recrEnd t + nf + nr) :=
  fun r => .var (Fin.natAdd _ r)

variable (s : Fin ι'.nsorts) (c : Fin (ι'.nctors s))

theorem slotInterp_iotaRhs (η₀ : Head ζ₀ (.inductive ι')) (l : Level ℓ)
    (ms : ι'.SortIdx → Expr (ζ₀.snoc (.inductive ι)) ℓ n)
    (mins : (t : ι'.SortIdx) → Fin (ι'.allNctors t) → Expr (ζ₀.snoc (.inductive ι)) ℓ n)
    (fds : Fin (ι'.ctors s c).nfields → Expr (ζ₀.snoc (.inductive ι)) ℓ n)
    (recFds : Fin (ι'.ctors s c).nrecFields → Expr (ζ₀.snoc (.inductive ι)) ℓ n) :
    slotInterp Level.param sl ((B.map (.step .refl)).iotaRhs (.there η₀) ls l ps ms mins s c fds recFds) =
      B.iotaRhs η₀ ls l (fun q => slotInterp Level.param sl (ps q)) (fun t => slotInterp Level.param sl (ms t))
        (fun t c' => slotInterp Level.param sl (mins t c')) s c (fun q => slotInterp Level.param sl (fds q))
        (fun q => slotInterp Level.param sl (recFds q)) := by
  have key : (B.map (.step .refl)).iotaRhs (.there η₀) ls l ps ms mins s c fds recFds =
      ((B.iotaRhs η₀ ls l (argPs (.inl s) _ _) (argMs (.inl s) _ _) (argMins (.inl s) _ _) s c (argFds (.inl s) _ _)
        (argRecFds (.inl s) _ _)).map (.step .refl)).subst (argSubst (.inl s) ps ms mins fds recFds) := by
    rw [Inductive.iotaRhs_map, Inductive.iotaRhs_subst]
    simp only [argPs, argMs, argMins, argFds, argRecFds, Expr.map.var, Expr.subst_var, argSubst_param, argSubst_motive,
      argSubst_case, argSubst_field, argSubst_recField]
    rfl
  rw [key, slotInterp_map_subst, Inductive.iotaRhs_subst]
  simp only [argPs, argMs, argMins, argFds, argRecFds, Expr.subst_var, argSubst_param, argSubst_motive, argSubst_case,
    argSubst_field, argSubst_recField]

theorem slotInterp_iotaType (η₀ : Head ζ₀ (.inductive ι')) (ms : ι'.SortIdx → Expr (ζ₀.snoc (.inductive ι)) ℓ n)
    (fds : Fin (ι'.ctors s c).nfields → Expr (ζ₀.snoc (.inductive ι)) ℓ n)
    (recFds : Fin (ι'.ctors s c).nrecFields → Expr (ζ₀.snoc (.inductive ι)) ℓ n) :
    slotInterp Level.param sl ((B.map (.step .refl)).iotaType (.there η₀) ls ps ms s c fds recFds) =
      B.iotaType η₀ ls (fun q => slotInterp Level.param sl (ps q)) (fun t => slotInterp Level.param sl (ms t)) s c
        (fun q => slotInterp Level.param sl (fds q)) (fun q => slotInterp Level.param sl (recFds q)) := by
  rw [Inductive.iotaType, Inductive.iotaType, slotInterp_motiveResult]
  simp only [slotInterp_ctor_there, slotInterp_targetIndex]

theorem slotInterp_iotaLhs (η₀ : Head ζ₀ (.inductive ι')) (l : Level ℓ)
    (ms : ι'.SortIdx → Expr (ζ₀.snoc (.inductive ι)) ℓ n)
    (mins : (t : ι'.SortIdx) → Fin (ι'.allNctors t) → Expr (ζ₀.snoc (.inductive ι)) ℓ n)
    (fds : Fin (ι'.ctors s c).nfields → Expr (ζ₀.snoc (.inductive ι)) ℓ n)
    (recFds : Fin (ι'.ctors s c).nrecFields → Expr (ζ₀.snoc (.inductive ι)) ℓ n) :
    slotInterp Level.param sl ((B.map (.step .refl)).iotaLhs (.there η₀) ls l ps ms mins s c fds recFds) =
      B.iotaLhs η₀ ls l (fun q => slotInterp Level.param sl (ps q)) (fun t => slotInterp Level.param sl (ms t))
        (fun t c' => slotInterp Level.param sl (mins t c')) s c (fun q => slotInterp Level.param sl (fds q))
        (fun q => slotInterp Level.param sl (recFds q)) := by
  simp only [Inductive.iotaLhs, slotInterp_recr_there, slotInterp_ctor_there, slotInterp_targetIndex]

end Iota

section AuxIota

variable (E₀ : Env ζ₀) (I : Inductive ζ₀ ι) (a : Fin ι'.nnested)

theorem slotInterp_auxParams (η₀ : Head ζ₀ (.inductive ι')) (q : Fin (B.auxSorts a).containerSig.nparams) :
    slotInterp Level.param sl ((B.map (.step .refl)).auxParams (.there η₀) a ls ps q) =
      B.auxParams η₀ a ls (fun p => slotInterp Level.param sl (ps p)) q := by
  have hY : ((((B.map (.step .refl : ζ₀ ⟶ ζ₀.snoc (.inductive ι))).auxSorts a).params q).instSelf (.there η₀)) =
      (((B.auxSorts a).params q).instSelf η₀).map (.step .refl) :=
    (Expr.map_instSelf (.step .refl : ζ₀ ⟶ ζ₀.snoc (.inductive ι)) η₀ ((B.auxSorts a).params q)).symm
  simp only [Inductive.auxParams]
  rw [hY, ← Expr.map_instL, slotInterp_map_subst]

theorem slotInterp_ordinaryType {ιa : IndSig} (Ba : Inductive ζ₀ ιa) (sa : Fin ιa.nsorts) (c' : Fin (ιa.nctors sa))
    (f' : Fin (ιa.ctors sa c').nfields) (lvs : Fin ιa.nlevels → Level ℓ)
    (σ : Subst (ζ₀.snoc (.inductive ι)) ℓ (ιa.nparams + f'.val) n) :
    slotInterp Level.param sl ((((Ba.map (.step .refl)).ctors sa c').ordinary f').type{lvs}.subst σ) =
      (((Ba.ctors sa c').ordinary f').type{lvs}).subst (fun v => slotInterp Level.param sl (σ v)) := by
  have h : (((Ba.map (.step .refl : ζ₀ ⟶ ζ₀.snoc (.inductive ι))).ctors sa c').ordinary f').type =
      ((Ba.ctors sa c').ordinary f').type.map (.step .refl) := by
    simp [Inductive.map, Ctor.map, Field.map]
  rw [h, ← Expr.map_instL, slotInterp_map_subst]

theorem slotInterp_instantiatedType {ιa : IndSig} (Ba : Inductive ζ₀ ιa) (h₀ : Head ζ₀ (.inductive ιa))
    {nf ar : Nat} {tgt : ιa.SortIdx} (fd : RecField ζ₀ ιa nf ar tgt) (lvs : Fin ιa.nlevels → Level ℓ)
    (ps' : Fin ιa.nparams → Expr (ζ₀.snoc (.inductive ι)) ℓ n)
    (σ : Subst (ζ₀.snoc (.inductive ι)) ℓ (ιa.nparams + nf) n) :
    slotInterp Level.param sl ((fd.map (.step .refl)).instantiatedType (Ba.map (.step .refl)) (.there h₀) lvs ps' σ) =
      fd.instantiatedType Ba h₀ lvs (fun p => slotInterp Level.param sl (ps' p))
        (fun v => slotInterp Level.param sl (σ v)) := by
  have key : (fd.map (.step .refl)).instantiatedType (Ba.map (.step .refl)) (.there h₀) lvs ps' σ =
      ((fd.instantiatedType Ba h₀ lvs (fun p => (Expr.var (Fin.castAdd _ p) : Expr ζ₀ ℓ (ιa.nparams + (ιa.nparams + nf))))
        (fun v => .var (Fin.natAdd _ v))).map (.step .refl)).subst (Fin.append ps' σ) := by
    rw [RecField.instantiatedType_map, RecField.instantiatedType_subst]
    simp only [Expr.map.var, Expr.subst_var, Fin.append_left]
    congr 1
    funext v
    simp only [Subst.comp, Subst.map, Expr.map.var, Expr.subst_var, Fin.append_right]
  rw [key, slotInterp_map_subst, RecField.instantiatedType_subst]
  simp only [Expr.subst_var, Fin.append_left]
  congr 1
  funext v
  simp only [Subst.comp, Expr.subst_var, Fin.append_right]

variable (c : Fin (ι'.auxNctors a))

theorem slotInterp_auxIotaType (E₀ : Env ζ₀) (I : Inductive ζ₀ ι) (η₀ : Head ζ₀ (.inductive ι'))
    (ms : ι'.SortIdx → Expr (ζ₀.snoc (.inductive ι)) ℓ n)
    (fds : Fin (ι'.auxCtors a c).ctorNfields → Expr (ζ₀.snoc (.inductive ι)) ℓ n)
    (recFds : Fin (ι'.auxCtors a c).ctorNrecFields → Expr (ζ₀.snoc (.inductive ι)) ℓ n) :
    slotInterp Level.param sl ((E₀.snoc (.inductive I)).auxIotaType (.there η₀) ls ps ms a c fds recFds) =
      E₀.auxIotaType η₀ ls (fun q => slotInterp Level.param sl (ps q)) (fun t => slotInterp Level.param sl (ms t)) a c
        (fun q => slotInterp Level.param sl (fds q)) (fun q => slotInterp Level.param sl (recFds q)) := by
  have key : (E₀.snoc (.inductive I)).auxIotaType (.there η₀) ls ps ms a c fds recFds =
      ((E₀.auxIotaType η₀ ls (argPs (.inr a) _ _) (argMs (.inr a) _ _) a c (argFds (.inr a) _ _)
        (argRecFds (.inr a) _ _)).map (.step .refl)).subst
          (argSubst (.inr a) ps ms (fun _ _ => .sort .zero) fds recFds) := by
    erw [Env.auxIotaType_map (E₁ := E₀) (E₂ := E₀.snoc (.inductive I)) (pre := .step .refl), Env.auxIotaType_subst]
    simp only [argPs, argMs, argFds, argRecFds, Expr.map.var, Expr.subst_var, argSubst_param, argSubst_motive,
      argSubst_field, argSubst_recField]
    rfl
  rw [key, slotInterp_map_subst, Env.auxIotaType_subst]
  simp only [argPs, argMs, argFds, argRecFds, Expr.subst_var, argSubst_param, argSubst_motive, argSubst_field,
    argSubst_recField]

theorem slotInterp_auxIotaLhs (E₀ : Env ζ₀) (I : Inductive ζ₀ ι) (η₀ : Head ζ₀ (.inductive ι')) (l : Level ℓ)
    (ms : ι'.SortIdx → Expr (ζ₀.snoc (.inductive ι)) ℓ n)
    (mins : (t : ι'.SortIdx) → Fin (ι'.allNctors t) → Expr (ζ₀.snoc (.inductive ι)) ℓ n)
    (fds : Fin (ι'.auxCtors a c).ctorNfields → Expr (ζ₀.snoc (.inductive ι)) ℓ n)
    (recFds : Fin (ι'.auxCtors a c).ctorNrecFields → Expr (ζ₀.snoc (.inductive ι)) ℓ n) :
    slotInterp Level.param sl ((E₀.snoc (.inductive I)).auxIotaLhs (.there η₀) ls l ps ms mins a c fds recFds) =
      E₀.auxIotaLhs η₀ ls l (fun q => slotInterp Level.param sl (ps q)) (fun t => slotInterp Level.param sl (ms t))
        (fun t c' => slotInterp Level.param sl (mins t c')) a c (fun q => slotInterp Level.param sl (fds q))
        (fun q => slotInterp Level.param sl (recFds q)) := by
  have key : (E₀.snoc (.inductive I)).auxIotaLhs (.there η₀) ls l ps ms mins a c fds recFds =
      ((E₀.auxIotaLhs η₀ ls l (argPs (.inr a) _ _) (argMs (.inr a) _ _) (argMins (.inr a) _ _) a c
        (argFds (.inr a) _ _) (argRecFds (.inr a) _ _)).map (.step .refl)).subst
          (argSubst (.inr a) ps ms mins fds recFds) := by
    erw [Env.auxIotaLhs_map (E₁ := E₀) (E₂ := E₀.snoc (.inductive I)) (pre := .step .refl), Env.auxIotaLhs_subst]
    simp only [argPs, argMs, argMins, argFds, argRecFds, Expr.map.var, Expr.subst_var, argSubst_param, argSubst_motive,
      argSubst_case, argSubst_field, argSubst_recField]
    rfl
  rw [key, slotInterp_map_subst, Env.auxIotaLhs_subst]
  simp only [argPs, argMs, argMins, argFds, argRecFds, Expr.subst_var, argSubst_param, argSubst_motive, argSubst_case,
    argSubst_field, argSubst_recField]

theorem slotInterp_auxIotaRhs (η₀ : Head ζ₀ (.inductive ι')) (l : Level ℓ)
    (ms : ι'.SortIdx → Expr (ζ₀.snoc (.inductive ι)) ℓ n)
    (mins : (t : ι'.SortIdx) → Fin (ι'.allNctors t) → Expr (ζ₀.snoc (.inductive ι)) ℓ n)
    (fds : Fin (ι'.auxCtors a c).ctorNfields → Expr (ζ₀.snoc (.inductive ι)) ℓ n)
    (recFds : Fin (ι'.auxCtors a c).ctorNrecFields → Expr (ζ₀.snoc (.inductive ι)) ℓ n) :
    slotInterp Level.param sl ((B.map (.step .refl)).auxIotaRhs (.there η₀) ls l ps ms mins a c fds recFds) =
      B.auxIotaRhs η₀ ls l (fun q => slotInterp Level.param sl (ps q)) (fun t => slotInterp Level.param sl (ms t))
        (fun t c' => slotInterp Level.param sl (mins t c')) a c (fun q => slotInterp Level.param sl (fds q))
        (fun q => slotInterp Level.param sl (recFds q)) := by
  have key : (B.map (.step .refl)).auxIotaRhs (.there η₀) ls l ps ms mins a c fds recFds =
      ((B.auxIotaRhs η₀ ls l (argPs (.inr a) _ _) (argMs (.inr a) _ _) (argMins (.inr a) _ _) a c
        (argFds (.inr a) _ _) (argRecFds (.inr a) _ _)).map (.step .refl)).subst
          (argSubst (.inr a) ps ms mins fds recFds) := by
    rw [Inductive.auxIotaRhs_map, Inductive.auxIotaRhs_subst]
    simp only [argPs, argMs, argMins, argFds, argRecFds, Expr.map.var, Expr.subst_var, argSubst_param, argSubst_motive,
      argSubst_case, argSubst_field, argSubst_recField]
    rfl
  rw [key, slotInterp_map_subst, Inductive.auxIotaRhs_subst]
  simp only [argPs, argMs, argMins, argFds, argRecFds, Expr.subst_var, argSubst_param, argSubst_motive, argSubst_case,
    argSubst_field, argSubst_recField]

end AuxIota

end OlderHeads

theorem recrSubst_slotInterp {ι' : IndSig} {s : ι'.SortIdx} {n : Nat}
    (ps : Fin ι'.nparams → Expr (ζ₀.snoc (.inductive ι)) ℓ n) (ms : ι'.SortIdx → Expr (ζ₀.snoc (.inductive ι)) ℓ n)
    (mins : (t : ι'.SortIdx) → Fin (ι'.allNctors t) → Expr (ζ₀.snoc (.inductive ι)) ℓ n)
    (is : Fin (ι'.allNindices s) → Expr (ζ₀.snoc (.inductive ι)) ℓ n) (maj : Expr (ζ₀.snoc (.inductive ι)) ℓ n) :
    Inductive.recrSubst (s := s) (fun p => slotInterp Level.param sl (ps p)) (fun t => slotInterp Level.param sl (ms t))
        (fun t c => slotInterp Level.param sl (mins t c)) (fun i => slotInterp Level.param sl (is i))
        (slotInterp Level.param sl maj) =
      fun q => slotInterp Level.param sl (Inductive.recrSubst ps ms mins is maj q) := by
  funext q
  obtain ⟨b, rfl⟩ := IndSig.RecrBinder.resolve_surjective q
  cases b with
  | param p => rw [Inductive.recrSubst_param, Inductive.recrSubst_param]
  | motive t => rw [Inductive.recrSubst_motive, Inductive.recrSubst_motive]
  | case t c => rw [Inductive.recrSubst_case, Inductive.recrSubst_case]
  | index i => rw [Inductive.recrSubst_index, Inductive.recrSubst_index]
  | major => rw [Inductive.recrSubst_major, Inductive.recrSubst_major]

theorem allRecrTele_map' {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    (pre : E₁.as ⟶ E₂.as) {ℓ : Nat} {ι : IndSig}
    (η : Head ζ₁ (.inductive ι)) (s : ι.SortIdx)
    (ls : Fin ι.nlevels → Level ℓ) (l : Level ℓ) :
    (E₁.allRecrTele η s ls l).map pre.sigs = E₂.allRecrTele (η.map pre.sigs) s ls l := by
  unfold Env.allRecrTele Env.primaryMotiveBinders Env.auxMotiveBinders
    Env.primaryCaseBinders Env.auxCaseBinders
  change Tele.snoc (Ctx.map pre.sigs _) _ = Tele.snoc _ _
  simp only [Ctx.map_append, Ctx.map_instL, Ctx.ofTypes_map,
    Env.allMotiveType_map, Env.allCaseFnType_map, Env.allIndexTele_map,
    Inductive.sortType_map, Expr.map_wkN, Expr.map.var, Env.get_map pre, Entry.block_map,
    Inductive.map]
  refine congrArg (fun x => Tele.snoc x _) (congrArg (fun x => x ++ _) ?_)
  refine congrArg₂ (· ++ ·) (congrArg (fun x => _ ++ x) ?_) ?_
  · congr 1; funext tag; congr 1; funext t; cases t <;> rfl
  · congr 1; funext tag; congr 1; funext t; cases t <;> rfl

theorem allRecrTele_snoc (E₀ : Env ζ₀) (I : Inductive ζ₀ ι) {ι' : IndSig} (η₀ : Head ζ₀ (.inductive ι'))
    (s : ι'.SortIdx) (ls : Fin ι'.nlevels → Level ℓ) (l : Level ℓ) :
    (E₀.snoc (.inductive I)).allRecrTele (.there η₀) s ls l = (E₀.allRecrTele η₀ s ls l).map (.step .refl) :=
  (allRecrTele_map' (E₁ := E₀) (E₂ := E₀.snoc (.inductive I)) (.step .refl) η₀ s ls l).symm

theorem slotInterp_recrBinderType (E₀ : Env ζ₀) (I : Inductive ζ₀ ι) {ι' : IndSig} (η₀ : Head ζ₀ (.inductive ι'))
    {s : ι'.SortIdx} (ls : Fin ι'.nlevels → Level ℓ) (l : Level ℓ) {n : Nat}
    (ps : Fin ι'.nparams → Expr (ζ₀.snoc (.inductive ι)) ℓ n) (ms : ι'.SortIdx → Expr (ζ₀.snoc (.inductive ι)) ℓ n)
    (mins : (t : ι'.SortIdx) → Fin (ι'.allNctors t) → Expr (ζ₀.snoc (.inductive ι)) ℓ n)
    (is : Fin (ι'.allNindices s) → Expr (ζ₀.snoc (.inductive ι)) ℓ n) (maj : Expr (ζ₀.snoc (.inductive ι)) ℓ n)
    (b : IndSig.RecrBinder ι' s) :
    slotInterp Level.param sl ((E₀.snoc (.inductive I)).recrBinderType (.there η₀) ls l ps ms is b) =
      E₀.recrBinderType η₀ ls l (fun p => slotInterp Level.param sl (ps p)) (fun t => slotInterp Level.param sl (ms t))
        (fun i => slotInterp Level.param sl (is i)) b := by
  rw [← Env.allRecrTele_get_subst _ _ _ _ ps ms mins is maj b, allRecrTele_snoc, Ctx.get_map,
    slotInterp_map_subst, ← recrSubst_slotInterp, Env.allRecrTele_get_subst]

theorem snoc_get_there (E₀ : Env ζ₀) (I : Inductive ζ₀ ι) {sig : Sig} (η₀ : Head ζ₀ sig) :
    (E₀.snoc (.inductive I)).get (.there η₀) = (E₀.get η₀).map (.step .refl) :=
  Env.get_map (E₁ := E₀) (E₂ := E₀.snoc (.inductive I)) (.step .refl) η₀

theorem snoc_constType (E₀ : Env ζ₀) (I : Inductive ζ₀ ι) {kind : ConstKind} {nlevels : Nat}
    (η₀ : Head ζ₀ (.const kind nlevels)) :
    ((E₀.snoc (.inductive I)).get (.there η₀)).constType = (E₀.get η₀).constType.map (.step .refl) := by
  rw [snoc_get_there]
  cases E₀.get η₀ <;> rfl

theorem snoc_defValue (E₀ : Env ζ₀) (I : Inductive ζ₀ ι) {nlevels : Nat} (η₀ : Head ζ₀ (.const .def nlevels)) :
    ((E₀.snoc (.inductive I)).get (.there η₀)).defValue = (E₀.get η₀).defValue.map (.step .refl) := by
  rw [snoc_get_there]
  cases E₀.get η₀; rfl

theorem snoc_eqHead (E₀ : Env ζ₀) (I : Inductive ζ₀ ι) (η₀ : Head ζ₀ .quot) :
    ((E₀.snoc (.inductive I)).get (.there η₀)).eqHead = .there (E₀.get η₀).eqHead := by
  rw [snoc_get_there]
  cases E₀.get η₀; rfl

theorem slotInterp_wkClosed_map {n : Nat} (Y : Expr ζ₀ ℓ 0) :
    slotInterp Level.param sl ((Y.map (.step .refl) : Expr (ζ₀.snoc (.inductive ι)) ℓ 0).wkClosed (n := n)) =
      Y.wkClosed (n := N + n) := by
  have h₁ := Expr.wkClosed_subst (Y.map (.step .refl) : Expr (ζ₀.snoc (.inductive ι)) ℓ 0)
    (m := 0) (n := n) (fun v => v.elim0)
  have h₂ := Expr.wkClosed_subst Y (m := 0) (n := N + n)
    (fun v => slotInterp Level.param sl ((fun v : Fin 0 => v.elim0 : Subst (ζ₀.snoc (.inductive ι)) ℓ 0 n) v))
  change (Y.map (.step .refl)).subst _ = _ at h₁
  change Y.subst _ = _ at h₂
  rw [← h₁, slotInterp_map_subst, h₂]

theorem slotInterp_relType {n : Nat} (α : Expr (ζ₀.snoc (.inductive ι)) ℓ n) :
    slotInterp Level.param sl (Quot.relType α) = Quot.relType (slotInterp Level.param sl α) := by
  simp only [Quot.relType, slotInterp_forallE, slotInterp_sort, slotInterp_wk]

theorem slotInterp_motiveType {n : Nat} (η₀ : Head ζ₀ .quot) (l : Level ℓ) (α r : Expr (ζ₀.snoc (.inductive ι)) ℓ n) :
    slotInterp Level.param sl (Quot.motiveType (.there η₀) l α r) =
      Quot.motiveType η₀ l (slotInterp Level.param sl α) (slotInterp Level.param sl r) := by
  simp only [Quot.motiveType, slotInterp_forallE, slotInterp_quot_there, slotInterp_sort]

theorem slotInterp_minorType {n : Nat} (η₀ : Head ζ₀ .quot) (l : Level ℓ) (α r β : Expr (ζ₀.snoc (.inductive ι)) ℓ n) :
    slotInterp Level.param sl (Quot.minorType (.there η₀) l α r β) =
      Quot.minorType η₀ l (slotInterp Level.param sl α) (slotInterp Level.param sl r) (slotInterp Level.param sl β) := by
  simp only [Quot.minorType, Quot.minorQuotMk, slotInterp_forallE, slotInterp_app, slotInterp_quotMk_there,
    slotInterp_var, slotInterp_wk, Fin.natAdd_last]

theorem slotInterp_compatType {n : Nat} (ηeq : Head ζ₀ (.inductive Eq.sig)) (l : Level ℓ)
    (α r β f : Expr (ζ₀.snoc (.inductive ι)) ℓ n) :
    slotInterp Level.param sl (Quot.compatType (.there ηeq) l α r β f) =
      Quot.compatType ηeq l (slotInterp Level.param sl α) (slotInterp Level.param sl r)
        (slotInterp Level.param sl β) (slotInterp Level.param sl f) := by
  simp only [Quot.compatType, Quot.eqApp, Expr.appList, List.foldl, slotInterp_forallE, slotInterp_app,
    slotInterp_ind_there, slotInterp_var, slotInterp_wk, Fin.natAdd_last, Fin.natAdd_castSucc]
  congr 3
  congr 1 <;> funext ⟨i, hi⟩ <;> rcases i with _ | _ | i
  · change slotInterp Level.param sl β.wk.wk.wk = (slotInterp Level.param sl β).wk.wk.wk
    simp only [slotInterp_wk]
  · change slotInterp Level.param sl (f.wk.wk.wk.app (.var (Fin.last n).castSucc.castSucc)) = _
    simp [slotInterp_app, slotInterp_var, slotInterp_wk, Fin.natAdd_castSucc, Fin.natAdd_last]
  · exact absurd hi (by simp)
  · change slotInterp Level.param sl (f.wk.wk.wk.app (.var (Fin.last (n + 1)).castSucc)) = _
    simp [slotInterp_app, slotInterp_var, slotInterp_wk, Fin.natAdd_castSucc, Fin.natAdd_last]
    rfl
  · exact absurd hi (by simp)
  · exact absurd hi (by simp)

open Classical in
theorem forall_mem_union {P : Slot ι ℓ → Prop} {S₁ S₂ : Finset (Slot ι ℓ)} (h₁ : ∀ x ∈ S₁, P x)
    (h₂ : ∀ x ∈ S₂, P x) : ∀ x ∈ S₁ ∪ S₂, P x :=
  fun x hx => (Finset.mem_union.mp hx).elim (h₁ x) (h₂ x)

private theorem slotInterp_allMotiveType {E₀ : Env ζ₀} {I : Inductive ζ₀ ι}
    {ι' : IndSig} (η₀ : Head ζ₀ (.inductive ι')) {n : Nat}
    (ls : Fin ι'.nlevels → Level ℓ) (u : Level ℓ)
    (ps : Fin ι'.nparams → Expr (ζ₀.snoc (.inductive ι)) ℓ n) (t : ι'.SortIdx) :
    slotInterp Level.param sl ((E₀.snoc (.inductive I)).allMotiveType (.there η₀) ls ps u t) =
      E₀.allMotiveType η₀ ls (fun q => slotInterp Level.param sl (ps q)) u t := by
  simpa only [Env.recrBinderType] using
    slotInterp_recrBinderType sl E₀ I η₀ (s := t) ls u ps (fun _ => .sort .zero)
      (fun _ _ => .sort .zero) (fun _ => .sort .zero) (.sort .zero) (.motive t)

private theorem slotInterp_allCaseFnType {E₀ : Env ζ₀} {I : Inductive ζ₀ ι}
    {ι' : IndSig} (η₀ : Head ζ₀ (.inductive ι')) {n : Nat}
    (ls : Fin ι'.nlevels → Level ℓ)
    (ps : Fin ι'.nparams → Expr (ζ₀.snoc (.inductive ι)) ℓ n)
    (ms : ι'.SortIdx → Expr (ζ₀.snoc (.inductive ι)) ℓ n)
    (t : ι'.SortIdx) (c : Fin (ι'.allNctors t)) :
    slotInterp Level.param sl ((E₀.snoc (.inductive I)).allCaseFnType (.there η₀) ls ps ms t c) =
      E₀.allCaseFnType η₀ ls (fun q => slotInterp Level.param sl (ps q))
        (fun v => slotInterp Level.param sl (ms v)) t c := by
  simpa only [Env.recrBinderType] using
    slotInterp_recrBinderType sl E₀ I η₀ (s := t) ls .zero ps ms
      (fun _ _ => .sort .zero) (fun _ => .sort .zero) (.sort .zero) (.case t c)

open Classical in
private theorem slots_sound_iota {E₀ : Env ζ₀} {I : Inductive ζ₀ ι}
    {K : HeadRuleSet (ζ₀.snoc (.inductive ι))} {n : Nat}
    {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n} {ι' : IndSig} {η₀ : Head ζ₀ (.inductive ι')}
    {s : Fin ι'.nsorts} {c : Fin (ι'.nctors s)}
    {ls : Fin ι'.nlevels → Level ℓ} {u : Level ℓ}
    {ps : Fin ι'.nparams → Expr (ζ₀.snoc (.inductive ι)) ℓ n}
    {ms : ι'.SortIdx → Expr (ζ₀.snoc (.inductive ι)) ℓ n}
    {mins : (t : ι'.SortIdx) → Fin (ι'.allNctors t) → Expr (ζ₀.snoc (.inductive ι)) ℓ n}
    {fds : Fin (ι'.ctors s c).nfields → Expr (ζ₀.snoc (.inductive ι)) ℓ n}
    {recFds : Fin (ι'.ctors s c).nrecFields → Expr (ζ₀.snoc (.inductive ι)) ℓ n}
    (hal : ((E₀.snoc (.inductive I)).get (.there η₀)).block.RecAllowed ls u)
    (ihps : ∀ p, SlotsSound E₀ I K Γ (ps p) (ps p) (((E₀.snoc (.inductive I)).get (.there η₀)).block.paramType ls ps p))
    (ihms : ∀ t, SlotsSound E₀ I K Γ (ms t) (ms t) ((E₀.snoc (.inductive I)).allMotiveType (.there η₀) ls ps u t))
    (ihmins : ∀ t c', SlotsSound E₀ I K Γ (mins t c') (mins t c')
      ((E₀.snoc (.inductive I)).allCaseFnType (.there η₀) ls ps ms t c'))
    (ihf : ∀ f, SlotsSound E₀ I K Γ (fds f) (fds f)
      ((((E₀.snoc (.inductive I)).get (.there η₀)).block.ctors s c).ordinaryFieldExpr ls ps fds f))
    (ihr : ∀ f, SlotsSound E₀ I K Γ (recFds f) (recFds f)
      ((((E₀.snoc (.inductive I)).get (.there η₀)).block.ctors s c).recursiveFieldExpr
        ((E₀.snoc (.inductive I)).get (.there η₀)).block (.there η₀) ls ps fds f))
    (iht : SlotsSound E₀ I K Γ (((E₀.snoc (.inductive I)).get (.there η₀)).block.iotaType (.there η₀) ls ps ms s c fds recFds)
      (((E₀.snoc (.inductive I)).get (.there η₀)).block.iotaType (.there η₀) ls ps ms s c fds recFds) (.sort u))
    (ihl : SlotsSound E₀ I K Γ (((E₀.snoc (.inductive I)).get (.there η₀)).block.iotaLhs (.there η₀) ls u ps ms mins s c fds recFds)
      (((E₀.snoc (.inductive I)).get (.there η₀)).block.iotaLhs (.there η₀) ls u ps ms mins s c fds recFds)
      (((E₀.snoc (.inductive I)).get (.there η₀)).block.iotaType (.there η₀) ls ps ms s c fds recFds))
    (ihra : SlotsSound E₀ I K Γ (((E₀.snoc (.inductive I)).get (.there η₀)).block.iotaRhs (.there η₀) ls u ps ms mins s c fds recFds)
      (((E₀.snoc (.inductive I)).get (.there η₀)).block.iotaRhs (.there η₀) ls u ps ms mins s c fds recFds)
      (((E₀.snoc (.inductive I)).get (.there η₀)).block.iotaType (.there η₀) ls ps ms s c fds recFds)) :
    SlotsSound E₀ I K Γ
      (((E₀.snoc (.inductive I)).get (.there η₀)).block.iotaLhs (.there η₀) ls u ps ms mins s c fds recFds)
      (((E₀.snoc (.inductive I)).get (.there η₀)).block.iotaRhs (.there η₀) ls u ps ms mins s c fds recFds)
      (((E₀.snoc (.inductive I)).get (.there η₀)).block.iotaType (.there η₀) ls ps ms s c fds recFds) := by
  obtain ⟨Sp, hPp, hBp⟩ := slotsSound_family ihps
  obtain ⟨Sm, hPm, hBm⟩ := slotsSound_family ihms
  obtain ⟨Sc, hPc, hBc⟩ := slotsSound_family (α := (t : ι'.SortIdx) × Fin (ι'.allNctors t))
    (fun x => ihmins x.1 x.2)
  obtain ⟨Sf, hPf, hBf⟩ := slotsSound_family ihf
  obtain ⟨Sr, hPr, hBr⟩ := slotsSound_family ihr
  obtain ⟨S₁, hP₁, g₁⟩ := iht
  obtain ⟨S₂, hP₂, g₂⟩ := ihl
  obtain ⟨S₃, hP₃, g₃⟩ := ihra
  refine ⟨Sp ∪ Sm ∪ Sc ∪ Sf ∪ Sr ∪ S₁ ∪ S₂ ∪ S₃, forall_mem_union (forall_mem_union (forall_mem_union
    (forall_mem_union (forall_mem_union (forall_mem_union (forall_mem_union hPp hPm) hPc) hPf) hPr) hP₁) hP₂)
    hP₃, fun Ω sl hΓ hsl => ?_⟩
  have hB : ((E₀.snoc (.inductive I)).get (.there η₀)).block = (E₀.get η₀).block.map (.step .refl) :=
    Entry.block_map _ _
  have hps := fun p => hBp p Ω sl hΓ fun x hx => hsl x (by simp only [Finset.mem_union, hx, true_or])
  simp only [hB, slotInterp_paramType] at hps
  have hms : ∀ t, E₀[Ω ++ slotInterpCtx Level.param sl Γ] ⊢ slotInterp Level.param sl (ms t) :
      E₀.allMotiveType η₀ ls (fun q => slotInterp Level.param sl (ps q)) u t := fun t => by
    have h := hBm t Ω sl hΓ fun x hx => hsl x (by simp only [Finset.mem_union, hx, true_or, or_true])
    simpa only [slotInterp_allMotiveType] using h
  have hmins : ∀ t c', E₀[Ω ++ slotInterpCtx Level.param sl Γ] ⊢ slotInterp Level.param sl (mins t c') :
      E₀.allCaseFnType η₀ ls (fun q => slotInterp Level.param sl (ps q))
        (fun v => slotInterp Level.param sl (ms v)) t c' := fun t c' => by
    have h := hBc ⟨t, c'⟩ Ω sl hΓ fun x hx => hsl x (by simp only [Finset.mem_union, hx, true_or, or_true])
    simpa only [slotInterp_allCaseFnType] using h
  have hf : ∀ f, E₀[Ω ++ slotInterpCtx Level.param sl Γ] ⊢ slotInterp Level.param sl (fds f) :
      ((E₀.get η₀).block.ctors s c).ordinaryFieldExpr ls
        (fun q => slotInterp Level.param sl (ps q)) (fun q => slotInterp Level.param sl (fds q)) f := by
    intro f
    have h := hBf f Ω sl hΓ fun x hx => hsl x (by simp only [Finset.mem_union, hx, true_or, or_true])
    rw [← slotInterp_ordinaryFieldExpr, ← hB]
    exact h
  have hr' : ∀ f, E₀[Ω ++ slotInterpCtx Level.param sl Γ] ⊢ slotInterp Level.param sl (recFds f) :
      ((E₀.get η₀).block.ctors s c).recursiveFieldExpr
        (E₀.get η₀).block η₀ ls (fun q => slotInterp Level.param sl (ps q))
        (fun q => slotInterp Level.param sl (fds q)) f := by
    intro f
    have h := hBr f Ω sl hΓ fun x hx => hsl x (by simp only [Finset.mem_union, hx, true_or, or_true])
    rw [← slotInterp_recursiveFieldExpr, ← hB]
    exact h
  have ht := g₁ Ω sl hΓ fun x hx => hsl x (by simp only [Finset.mem_union, hx, true_or, or_true])
  have hl := g₂ Ω sl hΓ fun x hx => hsl x (by simp only [Finset.mem_union, hx, true_or, or_true])
  have hra := g₃ Ω sl hΓ fun x hx => hsl x (by simp only [Finset.mem_union, hx, or_true])
  simp only [hB, slotInterp_iotaType, slotInterp_iotaLhs, slotInterp_iotaRhs, slotInterp_sort] at ht hl hra
  have hal' : (E₀.get η₀).block.RecAllowed ls u := by
    rw [hB] at hal; exact (Inductive.recAllowed_map _ _ _ _).mp hal
  have h := Defeq.iota hal' hps hms hmins hf hr' ht hl hra
  simp only [hB, slotInterp_iotaType, slotInterp_iotaLhs, slotInterp_iotaRhs]
  exact h

private theorem slotInterp_auxIota_ordinaryField {E₀ : Env ζ₀} {I : Inductive ζ₀ ι}
    {ι' : IndSig} {η₀ : Head ζ₀ (.inductive ι')} {a : Fin ι'.nnested}
    {c : Fin (ι'.auxNctors a)} {n : Nat} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
    {Ω : Ctx ζ₀ ℓ 0 N} {sl : Slot ι ℓ → Expr ζ₀ ℓ N}
    {ls : Fin ι'.nlevels → Level ℓ} {ps : Fin ι'.nparams → Expr (ζ₀.snoc (.inductive ι)) ℓ n}
    {fds : Fin (ι'.auxCtors a c).ctorNfields → Expr (ζ₀.snoc (.inductive ι)) ℓ n}
    (f : Fin (ι'.auxCtors a c).ctorNfields)
    (h : E₀[Ω ++ slotInterpCtx Level.param sl Γ] ⊢ slotInterp Level.param sl (fds f) :
      slotInterp Level.param sl (let I₁ := ((E₀.snoc (.inductive I)).get (.there η₀)).block
       let aux := I₁.auxSorts a
       let I_a := ((E₀.snoc (.inductive I)).get aux.head).block
       let c' := c.cast aux.nctors_eq.symm
       ((I_a.ctors aux.sort c').ordinary (f.cast (aux.ctorArity_eq c).1.symm)).type{I₁.auxLevels a ls}.subst
         (Fin.append (I₁.auxParams (.there η₀) a ls ps)
           fun previous : Fin f.val => fds (previous.castLE f.isLt.le)))) :
    E₀[Ω ++ slotInterpCtx Level.param sl Γ] ⊢
      slotInterp Level.param sl (fds f) :
      let I₀ := (E₀.get η₀).block
      let aux := I₀.auxSorts a
      let I_a := (E₀.get aux.head).block
      let c' := c.cast aux.nctors_eq.symm
      ((I_a.ctors aux.sort c').ordinary (f.cast (aux.ctorArity_eq c).1.symm)).type{I₀.auxLevels a ls}.subst
        (Fin.append (I₀.auxParams η₀ a ls (fun q => slotInterp Level.param sl (ps q)))
          fun previous : Fin f.val => slotInterp Level.param sl (fds (previous.castLE f.isLt.le))) := by
  have hB : ((E₀.snoc (.inductive I)).get (.there η₀)).block = (E₀.get η₀).block.map (.step .refl) :=
    Entry.block_map _ _
  have hIa : ((E₀.snoc (.inductive I)).get (((E₀.get η₀).block.map (.step .refl)).auxSorts a).head).block =
      (E₀.get ((E₀.get η₀).block.auxSorts a).head).block.map (.step .refl) := by
    change ((E₀.snoc (.inductive I)).get (.there ((E₀.get η₀).block.auxSorts a).head)).block = _
    rw [snoc_get_there]
    exact Entry.block_map _ _
  dsimp only at h ⊢
  rw [hB] at h
  rw [hIa] at h
  have e := slotInterp_ordinaryType sl (E₀.get ((E₀.get η₀).block.auxSorts a).head).block
    ((E₀.get η₀).block.auxSorts a).sort (c.cast ((E₀.get η₀).block.auxSorts a).nctors_eq.symm)
    (f.cast (((E₀.get η₀).block.auxSorts a).ctorArity_eq c).1.symm) ((E₀.get η₀).block.auxLevels a ls)
    (Fin.append (((E₀.get η₀).block.map (.step .refl)).auxParams (.there η₀) a ls ps)
      fun previous : Fin f.val => fds (previous.castLE f.isLt.le))
  refine (congrArg (fun T => E₀[Ω ++ slotInterpCtx Level.param sl Γ] ⊢ slotInterp Level.param sl (fds f) : T)
    ?_).mp h
  refine e.trans ?_
  congr 1
  funext v
  refine Fin.addCases (fun q => ?_) (fun j => ?_) v
  · erw [Fin.append_left, Fin.append_left]
    exact slotInterp_auxParams sl _ ls ps a η₀ q
  · erw [Fin.append_right, Fin.append_right]

private theorem slotInterp_auxIota_recursiveField {E₀ : Env ζ₀} {I : Inductive ζ₀ ι}
    {ι' : IndSig} {η₀ : Head ζ₀ (.inductive ι')} {a : Fin ι'.nnested}
    {c : Fin (ι'.auxNctors a)} {n : Nat} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
    {Ω : Ctx ζ₀ ℓ 0 N} {sl : Slot ι ℓ → Expr ζ₀ ℓ N}
    {ls : Fin ι'.nlevels → Level ℓ} {ps : Fin ι'.nparams → Expr (ζ₀.snoc (.inductive ι)) ℓ n}
    {fds : Fin (ι'.auxCtors a c).ctorNfields → Expr (ζ₀.snoc (.inductive ι)) ℓ n}
    {recFds : Fin (ι'.auxCtors a c).ctorNrecFields → Expr (ζ₀.snoc (.inductive ι)) ℓ n}
    (f : Fin (ι'.auxCtors a c).ctorNrecFields)
    (h : E₀[Ω ++ slotInterpCtx Level.param sl Γ] ⊢ slotInterp Level.param sl (recFds f) :
      slotInterp Level.param sl (let I₁ := ((E₀.snoc (.inductive I)).get (.there η₀)).block
       let aux := I₁.auxSorts a
       let I_a := ((E₀.snoc (.inductive I)).get aux.head).block
       let c' := c.cast aux.nctors_eq.symm
       ((I_a.ctors aux.sort c').recursive (f.cast (aux.ctorArity_eq c).2.symm)).instantiatedType
         I_a aux.head (I₁.auxLevels a ls) (I₁.auxParams (.there η₀) a ls ps)
         (Fin.append (I₁.auxParams (.there η₀) a ls ps) fun g => fds (g.cast (aux.ctorArity_eq c).1)))) :
    E₀[Ω ++ slotInterpCtx Level.param sl Γ] ⊢
      slotInterp Level.param sl (recFds f) :
      let I₀ := (E₀.get η₀).block
      let aux := I₀.auxSorts a
      let I_a := (E₀.get aux.head).block
      let c' := c.cast aux.nctors_eq.symm
      ((I_a.ctors aux.sort c').recursive (f.cast (aux.ctorArity_eq c).2.symm)).instantiatedType
        I_a aux.head (I₀.auxLevels a ls) (I₀.auxParams η₀ a ls (fun q => slotInterp Level.param sl (ps q)))
        (Fin.append (I₀.auxParams η₀ a ls (fun q => slotInterp Level.param sl (ps q)))
          fun g => slotInterp Level.param sl (fds (g.cast (aux.ctorArity_eq c).1))) := by
  have hB : ((E₀.snoc (.inductive I)).get (.there η₀)).block = (E₀.get η₀).block.map (.step .refl) :=
    Entry.block_map _ _
  have hIa : ((E₀.snoc (.inductive I)).get (((E₀.get η₀).block.map (.step .refl)).auxSorts a).head).block =
      (E₀.get ((E₀.get η₀).block.auxSorts a).head).block.map (.step .refl) := by
    change ((E₀.snoc (.inductive I)).get (.there ((E₀.get η₀).block.auxSorts a).head)).block = _
    rw [snoc_get_there]
    exact Entry.block_map _ _
  dsimp only at h ⊢
  rw [hB] at h
  rw [hIa] at h
  erw [slotInterp_instantiatedType] at h
  have e1 : (fun p => slotInterp Level.param sl
      (((E₀.get η₀).block.map (.step .refl)).auxParams (.there η₀) a ls ps p)) =
      (E₀.get η₀).block.auxParams η₀ a ls (fun q => slotInterp Level.param sl (ps q)) :=
    funext fun p => slotInterp_auxParams sl _ ls ps a η₀ p
  rw [e1] at h
  refine (congrArg (fun T => E₀[Ω ++ slotInterpCtx Level.param sl Γ] ⊢ slotInterp Level.param sl (recFds f) : T)
    ?_).mp h
  congr 1
  funext v
  refine Fin.addCases (fun q => ?_) (fun j => ?_) v
  · erw [Fin.append_left, Fin.append_left]
    exact slotInterp_auxParams sl _ ls ps a η₀ q
  · erw [Fin.append_right, Fin.append_right]
    rfl

open Classical in
private theorem slots_sound_auxIota {E₀ : Env ζ₀} {I : Inductive ζ₀ ι}
    {K : HeadRuleSet (ζ₀.snoc (.inductive ι))} {n : Nat}
    {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n} {ι' : IndSig} {η₀ : Head ζ₀ (.inductive ι')}
    {a : Fin ι'.nnested} {c : Fin (ι'.auxNctors a)}
    {ls : Fin ι'.nlevels → Level ℓ} {u : Level ℓ}
    {ps : Fin ι'.nparams → Expr (ζ₀.snoc (.inductive ι)) ℓ n}
    {ms : ι'.SortIdx → Expr (ζ₀.snoc (.inductive ι)) ℓ n}
    {mins : (t : ι'.SortIdx) → Fin (ι'.allNctors t) → Expr (ζ₀.snoc (.inductive ι)) ℓ n}
    {fds : Fin (ι'.auxCtors a c).ctorNfields → Expr (ζ₀.snoc (.inductive ι)) ℓ n}
    {recFds : Fin (ι'.auxCtors a c).ctorNrecFields → Expr (ζ₀.snoc (.inductive ι)) ℓ n}
    (hal : ((E₀.snoc (.inductive I)).get (.there η₀)).block.RecAllowed ls u)
    (ihps : ∀ p, SlotsSound E₀ I K Γ (ps p) (ps p) (((E₀.snoc (.inductive I)).get (.there η₀)).block.paramType ls ps p))
    (ihms : ∀ t, SlotsSound E₀ I K Γ (ms t) (ms t) ((E₀.snoc (.inductive I)).allMotiveType (.there η₀) ls ps u t))
    (ihmins : ∀ t c', SlotsSound E₀ I K Γ (mins t c') (mins t c')
      ((E₀.snoc (.inductive I)).allCaseFnType (.there η₀) ls ps ms t c'))
    (ihf : ∀ f : Fin (ι'.auxCtors a c).ctorNfields, SlotsSound E₀ I K Γ (fds f) (fds f)
      (let I₁ := ((E₀.snoc (.inductive I)).get (.there η₀)).block
       let aux := I₁.auxSorts a
       let I_a := ((E₀.snoc (.inductive I)).get aux.head).block
       let c' := c.cast aux.nctors_eq.symm
       ((I_a.ctors aux.sort c').ordinary (f.cast (aux.ctorArity_eq c).1.symm)).type{I₁.auxLevels a ls}.subst
         (Fin.append (I₁.auxParams (.there η₀) a ls ps)
           fun previous : Fin f.val => fds (previous.castLE f.isLt.le))))
    (ihr : ∀ f : Fin (ι'.auxCtors a c).ctorNrecFields, SlotsSound E₀ I K Γ (recFds f) (recFds f)
      (let I₁ := ((E₀.snoc (.inductive I)).get (.there η₀)).block
       let aux := I₁.auxSorts a
       let I_a := ((E₀.snoc (.inductive I)).get aux.head).block
       let c' := c.cast aux.nctors_eq.symm
       ((I_a.ctors aux.sort c').recursive (f.cast (aux.ctorArity_eq c).2.symm)).instantiatedType
         I_a aux.head (I₁.auxLevels a ls) (I₁.auxParams (.there η₀) a ls ps)
         (Fin.append (I₁.auxParams (.there η₀) a ls ps) fun g => fds (g.cast (aux.ctorArity_eq c).1))))
    (iht : SlotsSound E₀ I K Γ ((E₀.snoc (.inductive I)).auxIotaType (.there η₀) ls ps ms a c fds recFds)
      ((E₀.snoc (.inductive I)).auxIotaType (.there η₀) ls ps ms a c fds recFds) (.sort u))
    (ihl : SlotsSound E₀ I K Γ ((E₀.snoc (.inductive I)).auxIotaLhs (.there η₀) ls u ps ms mins a c fds recFds)
      ((E₀.snoc (.inductive I)).auxIotaLhs (.there η₀) ls u ps ms mins a c fds recFds)
      ((E₀.snoc (.inductive I)).auxIotaType (.there η₀) ls ps ms a c fds recFds))
    (ihra : SlotsSound E₀ I K Γ (((E₀.snoc (.inductive I)).get (.there η₀)).block.auxIotaRhs (.there η₀) ls u ps ms mins a c fds recFds)
      (((E₀.snoc (.inductive I)).get (.there η₀)).block.auxIotaRhs (.there η₀) ls u ps ms mins a c fds recFds)
      ((E₀.snoc (.inductive I)).auxIotaType (.there η₀) ls ps ms a c fds recFds)) :
    SlotsSound E₀ I K Γ
      ((E₀.snoc (.inductive I)).auxIotaLhs (.there η₀) ls u ps ms mins a c fds recFds)
      (((E₀.snoc (.inductive I)).get (.there η₀)).block.auxIotaRhs (.there η₀) ls u ps ms mins a c fds recFds)
      ((E₀.snoc (.inductive I)).auxIotaType (.there η₀) ls ps ms a c fds recFds) := by
  obtain ⟨Sp, hPp, hBp⟩ := slotsSound_family ihps
  obtain ⟨Sm, hPm, hBm⟩ := slotsSound_family ihms
  obtain ⟨Sc, hPc, hBc⟩ := slotsSound_family (α := (t : ι'.SortIdx) × Fin (ι'.allNctors t))
    (fun x => ihmins x.1 x.2)
  obtain ⟨Sf, hPf, hBf⟩ := slotsSound_family ihf
  obtain ⟨Sr, hPr, hBr⟩ := slotsSound_family ihr
  obtain ⟨S₁, hP₁, g₁⟩ := iht
  obtain ⟨S₂, hP₂, g₂⟩ := ihl
  obtain ⟨S₃, hP₃, g₃⟩ := ihra
  refine ⟨Sp ∪ Sm ∪ Sc ∪ Sf ∪ Sr ∪ S₁ ∪ S₂ ∪ S₃, forall_mem_union (forall_mem_union (forall_mem_union
    (forall_mem_union (forall_mem_union (forall_mem_union (forall_mem_union hPp hPm) hPc) hPf) hPr) hP₁) hP₂)
    hP₃, fun Ω sl hΓ hsl => ?_⟩
  have hB : ((E₀.snoc (.inductive I)).get (.there η₀)).block = (E₀.get η₀).block.map (.step .refl) :=
    Entry.block_map _ _
  have hps := fun p => hBp p Ω sl hΓ fun x hx => hsl x (by simp only [Finset.mem_union, hx, true_or])
  simp only [hB, slotInterp_paramType] at hps
  have hms : ∀ t, E₀[Ω ++ slotInterpCtx Level.param sl Γ] ⊢ slotInterp Level.param sl (ms t) :
      E₀.allMotiveType η₀ ls (fun q => slotInterp Level.param sl (ps q)) u t := fun t => by
    have h := hBm t Ω sl hΓ fun x hx => hsl x (by simp only [Finset.mem_union, hx, true_or, or_true])
    simpa only [slotInterp_allMotiveType] using h
  have hmins : ∀ t c', E₀[Ω ++ slotInterpCtx Level.param sl Γ] ⊢ slotInterp Level.param sl (mins t c') :
      E₀.allCaseFnType η₀ ls (fun q => slotInterp Level.param sl (ps q))
        (fun v => slotInterp Level.param sl (ms v)) t c' := fun t c' => by
    have h := hBc ⟨t, c'⟩ Ω sl hΓ fun x hx => hsl x (by simp only [Finset.mem_union, hx, true_or, or_true])
    simpa only [slotInterp_allCaseFnType] using h
  have hf : ∀ f : Fin (ι'.auxCtors a c).ctorNfields, E₀[Ω ++ slotInterpCtx Level.param sl Γ] ⊢
      slotInterp Level.param sl (fds f) :
        let I₀ := (E₀.get η₀).block
        let aux := I₀.auxSorts a
        let I_a := (E₀.get aux.head).block
        let c' := c.cast aux.nctors_eq.symm
        ((I_a.ctors aux.sort c').ordinary (f.cast (aux.ctorArity_eq c).1.symm)).type{I₀.auxLevels a ls}.subst
          (Fin.append (I₀.auxParams η₀ a ls (fun q => slotInterp Level.param sl (ps q)))
            fun previous : Fin f.val => slotInterp Level.param sl (fds (previous.castLE f.isLt.le))) := by
    intro f
    exact slotInterp_auxIota_ordinaryField (η₀ := η₀) (c := c) (ls := ls) (ps := ps) (fds := fds)
      f (hBf f Ω sl hΓ fun x hx => hsl x (by simp only [Finset.mem_union, hx, true_or, or_true]))
  have hr' : ∀ f : Fin (ι'.auxCtors a c).ctorNrecFields, E₀[Ω ++ slotInterpCtx Level.param sl Γ] ⊢
      slotInterp Level.param sl (recFds f) :
        let I₀ := (E₀.get η₀).block
        let aux := I₀.auxSorts a
        let I_a := (E₀.get aux.head).block
        let c' := c.cast aux.nctors_eq.symm
        ((I_a.ctors aux.sort c').recursive (f.cast (aux.ctorArity_eq c).2.symm)).instantiatedType
          I_a aux.head (I₀.auxLevels a ls) (I₀.auxParams η₀ a ls (fun q => slotInterp Level.param sl (ps q)))
          (Fin.append (I₀.auxParams η₀ a ls (fun q => slotInterp Level.param sl (ps q)))
            fun g => slotInterp Level.param sl (fds (g.cast (aux.ctorArity_eq c).1))) := by
    intro f
    exact slotInterp_auxIota_recursiveField (η₀ := η₀) (c := c) (ls := ls) (ps := ps) (fds := fds)
      f (hBr f Ω sl hΓ fun x hx => hsl x (by simp only [Finset.mem_union, hx, true_or, or_true]))
  have ht := g₁ Ω sl hΓ fun x hx => hsl x (by simp only [Finset.mem_union, hx, true_or, or_true])
  have hl := g₂ Ω sl hΓ fun x hx => hsl x (by simp only [Finset.mem_union, hx, true_or, or_true])
  have hra := g₃ Ω sl hΓ fun x hx => hsl x (by simp only [Finset.mem_union, hx, or_true])
  simp only [hB, slotInterp_auxIotaType, slotInterp_auxIotaLhs, slotInterp_auxIotaRhs, slotInterp_sort] at ht hl hra
  have hal' : (E₀.get η₀).block.RecAllowed ls u := by
    rw [hB] at hal; exact (Inductive.recAllowed_map _ _ _ _).mp hal
  have h := Defeq.auxIota hal' hps hms hmins hf hr' ht hl hra
  simp only [hB, slotInterp_auxIotaType, slotInterp_auxIotaLhs, slotInterp_auxIotaRhs]
  exact h

section
variable {E₀ : Env ζ₀} {I : Inductive ζ₀ ι} {K : HeadRuleSet (ζ₀.snoc (.inductive ι))}
  {n : Nat} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}

open Classical in
private theorem slots_sound_appDF
    {l₁ l₂ f₁ f₂ a₁ a₂ t t'}
    (iht : SlotsSound E₀ I K Γ t t (.sort l₁))
    (iht' : SlotsSound E₀ I K (Γ.snoc t) t' t' (.sort l₂))
    (ihf : SlotsSound E₀ I K Γ f₁ f₂ (.forallE t t'))
    (iha : SlotsSound E₀ I K Γ a₁ a₂ t)
    (ihr : SlotsSound E₀ I K Γ (t'.inst a₁) (t'.inst a₂) (.sort l₂)) :
    SlotsSound E₀ I K Γ (.app f₁ a₁) (.app f₂ a₂) (t'.inst a₁) := by
  obtain ⟨S₁, hP₁, h₁⟩ := iht
  obtain ⟨S₂, hP₂, h₂⟩ := iht'
  obtain ⟨S₃, hP₃, h₃⟩ := ihf
  obtain ⟨S₄, hP₄, h₄⟩ := iha
  obtain ⟨S₅, hP₅, h₅⟩ := ihr
  refine ⟨S₁ ∪ S₂ ∪ S₃ ∪ S₄ ∪ S₅, forall_mem_union (forall_mem_union (forall_mem_union
    (forall_mem_union hP₁ hP₂) hP₃) hP₄) hP₅, fun Ω sl hΓ hsl => ?_⟩
  have ht := h₁ Ω sl hΓ fun x hx => hsl x (by simp [hx])
  have ht' := h₂ Ω sl (hΓ.snoc ⟨_, ht⟩) fun x hx => hsl x (by simp [hx])
  have hf := h₃ Ω sl hΓ fun x hx => hsl x (by simp [hx])
  have ha := h₄ Ω sl hΓ fun x hx => hsl x (by simp [hx])
  have hr := h₅ Ω sl hΓ fun x hx => hsl x (by simp [hx])
  simp only [slotInterp_inst] at hr ⊢
  exact .appDF ht ht' hf ha hr

open Classical in
private theorem slots_sound_lamDF
    {l₁ l₂ t₁ t₂ e₁' e₂' t'}
    (iht : SlotsSound E₀ I K Γ t₁ t₂ (.sort l₁))
    (iht' : SlotsSound E₀ I K (Γ.snoc t₁) t' t' (.sort l₂))
    (iht₂' : SlotsSound E₀ I K (Γ.snoc t₂) t' t' (.sort l₂))
    (ihe : SlotsSound E₀ I K (Γ.snoc t₁) e₁' e₂' t')
    (ihe' : SlotsSound E₀ I K (Γ.snoc t₂) e₁' e₂' t') :
    SlotsSound E₀ I K Γ (.lam t₁ e₁') (.lam t₂ e₂') (.forallE t₁ t') := by
  obtain ⟨S₁, hP₁, h₁⟩ := iht
  obtain ⟨S₂, hP₂, h₂⟩ := iht'
  obtain ⟨S₃, hP₃, h₃⟩ := iht₂'
  obtain ⟨S₄, hP₄, h₄⟩ := ihe
  obtain ⟨S₅, hP₅, h₅⟩ := ihe'
  refine ⟨S₁ ∪ S₂ ∪ S₃ ∪ S₄ ∪ S₅, forall_mem_union (forall_mem_union (forall_mem_union
    (forall_mem_union hP₁ hP₂) hP₃) hP₄) hP₅, fun Ω sl hΓ hsl => ?_⟩
  have ht := h₁ Ω sl hΓ fun x hx => hsl x (by simp [hx])
  have hΓ₁ := hΓ.snoc ⟨_, ht.left⟩
  have hΓ₂ := hΓ.snoc ⟨_, ht.right⟩
  exact .lamDF ht (h₂ Ω sl hΓ₁ fun x hx => hsl x (by simp [hx])) (h₃ Ω sl hΓ₂ fun x hx => hsl x (by simp [hx]))
    (h₄ Ω sl hΓ₁ fun x hx => hsl x (by simp [hx])) (h₅ Ω sl hΓ₂ fun x hx => hsl x (by simp [hx]))

open Classical in
private theorem slots_sound_forallEDF
    {l₁ l₂ t₁ t₂ t₁' t₂'}
    (iht : SlotsSound E₀ I K Γ t₁ t₂ (.sort l₁))
    (ih₁ : SlotsSound E₀ I K (Γ.snoc t₁) t₁' t₂' (.sort l₂))
    (ih₂ : SlotsSound E₀ I K (Γ.snoc t₂) t₁' t₂' (.sort l₂)) :
    SlotsSound E₀ I K Γ (.forallE t₁ t₁') (.forallE t₂ t₂') (.sort (.imax l₁ l₂)) := by
  obtain ⟨S₁, hP₁, h₁⟩ := iht
  obtain ⟨S₂, hP₂, h₂⟩ := ih₁
  obtain ⟨S₃, hP₃, h₃⟩ := ih₂
  refine ⟨S₁ ∪ S₂ ∪ S₃, forall_mem_union (forall_mem_union hP₁ hP₂) hP₃, fun Ω sl hΓ hsl => ?_⟩
  have ht := h₁ Ω sl hΓ fun x hx => hsl x (by simp [hx])
  have hb₁ := h₂ Ω sl (hΓ.snoc ⟨_, ht.left⟩) fun x hx => hsl x (by simp [hx])
  have hb₂ := h₃ Ω sl (hΓ.snoc ⟨_, ht.right⟩) fun x hx => hsl x (by simp [hx])
  simp only [slotInterp_forallE, slotInterp_sort] at ht hb₁ hb₂ ⊢
  exact .forallEDF ht hb₁ hb₂

open Classical in
private theorem slots_sound_beta
    {l₁ l₂ e t e' t'}
    (iht : SlotsSound E₀ I K Γ t t (.sort l₁))
    (iht' : SlotsSound E₀ I K (Γ.snoc t) t' t' (.sort l₂))
    (ihe' : SlotsSound E₀ I K (Γ.snoc t) e' e' t')
    (ihe : SlotsSound E₀ I K Γ e e t)
    (iht'e : SlotsSound E₀ I K Γ (t'.inst e) (t'.inst e) (.sort l₂))
    (ihee : SlotsSound E₀ I K Γ (e'.inst e) (e'.inst e) (t'.inst e)) :
    SlotsSound E₀ I K Γ (.app (.lam t e') e) (e'.inst e) (t'.inst e) := by
  obtain ⟨S₁, hP₁, h₁⟩ := iht
  obtain ⟨S₂, hP₂, h₂⟩ := iht'
  obtain ⟨S₃, hP₃, h₃⟩ := ihe'
  obtain ⟨S₄, hP₄, h₄⟩ := ihe
  obtain ⟨S₅, hP₅, h₅⟩ := iht'e
  obtain ⟨S₆, hP₆, h₆⟩ := ihee
  refine ⟨S₁ ∪ S₂ ∪ S₃ ∪ S₄ ∪ S₅ ∪ S₆, forall_mem_union (forall_mem_union (forall_mem_union
    (forall_mem_union (forall_mem_union hP₁ hP₂) hP₃) hP₄) hP₅) hP₆, fun Ω sl hΓ hsl => ?_⟩
  have ht := h₁ Ω sl hΓ fun x hx => hsl x (by simp [hx])
  have hΓ₁ := hΓ.snoc ⟨_, ht⟩
  have h5 := h₅ Ω sl hΓ fun x hx => hsl x (by simp [hx])
  have h6 := h₆ Ω sl hΓ fun x hx => hsl x (by simp [hx])
  simp only [slotInterp_inst] at h5 h6 ⊢
  exact .beta ht (h₂ Ω sl hΓ₁ fun x hx => hsl x (by simp [hx])) (h₃ Ω sl hΓ₁ fun x hx => hsl x (by simp [hx]))
    (h₄ Ω sl hΓ fun x hx => hsl x (by simp [hx])) h5 h6

open Classical in
private theorem slots_sound_zeta
    {l₁ l₂ t v r e'}
    (iht : SlotsSound E₀ I K Γ t t (.sort l₁))
    (ihv : SlotsSound E₀ I K Γ v v t)
    (ihr : SlotsSound E₀ I K Γ r r (.sort l₂))
    (ihe : SlotsSound E₀ I K Γ (e'.inst v) (e'.inst v) r) :
    SlotsSound E₀ I K Γ (.letE t v e') (e'.inst v) r := by
  obtain ⟨S₁, hP₁, h₁⟩ := iht
  obtain ⟨S₂, hP₂, h₂⟩ := ihv
  obtain ⟨S₃, hP₃, h₃⟩ := ihr
  obtain ⟨S₄, hP₄, h₄⟩ := ihe
  refine ⟨S₁ ∪ S₂ ∪ S₃ ∪ S₄, forall_mem_union (forall_mem_union (forall_mem_union hP₁ hP₂) hP₃) hP₄,
    fun Ω sl hΓ hsl => ?_⟩
  have h4 := h₄ Ω sl hΓ fun x hx => hsl x (by simp [hx])
  simp only [slotInterp_inst] at h4 ⊢
  exact .zeta (h₁ Ω sl hΓ fun x hx => hsl x (by simp [hx])) (h₂ Ω sl hΓ fun x hx => hsl x (by simp [hx]))
    (h₃ Ω sl hΓ fun x hx => hsl x (by simp [hx])) h4

open Classical in
private theorem slots_sound_eta
    {l₁ l₂ e t t'}
    (iht : SlotsSound E₀ I K Γ t t (.sort l₁))
    (iht' : SlotsSound E₀ I K (Γ.snoc t) t' t' (.sort l₂))
    (ihtw : SlotsSound E₀ I K (Γ.snoc t) t.wk t.wk (.sort l₁))
    (ihew : SlotsSound E₀ I K (Γ.snoc t) e.wk e.wk (.forallE t.wk (t'.wkFrom n)))
    (ihe : SlotsSound E₀ I K Γ e e (.forallE t t')) :
    SlotsSound E₀ I K Γ (.lam t (.app e.wk (.var (Fin.last n)))) e (.forallE t t') := by
  obtain ⟨S₁, hP₁, h₁⟩ := iht
  obtain ⟨S₂, hP₂, h₂⟩ := iht'
  obtain ⟨S₃, hP₃, h₃⟩ := ihtw
  obtain ⟨S₄, hP₄, h₄⟩ := ihew
  obtain ⟨S₅, hP₅, h₅⟩ := ihe
  refine ⟨S₁ ∪ S₂ ∪ S₃ ∪ S₄ ∪ S₅, forall_mem_union (forall_mem_union (forall_mem_union
    (forall_mem_union hP₁ hP₂) hP₃) hP₄) hP₅, fun Ω sl hΓ hsl => ?_⟩
  have ht := h₁ Ω sl hΓ fun x hx => hsl x (by simp [hx])
  have hΓ₁ := hΓ.snoc ⟨_, ht⟩
  have h3 := h₃ Ω sl hΓ₁ fun x hx => hsl x (by simp [hx])
  have h4 := h₄ Ω sl hΓ₁ fun x hx => hsl x (by simp [hx])
  simp only [slotInterp_lamE, slotInterp_forallE, slotInterp_app, slotInterp_var, Expr.wk, slotInterp_wkFrom,
    Fin.natAdd_last] at h3 h4 ⊢
  exact .eta ht (h₂ Ω sl hΓ₁ fun x hx => hsl x (by simp [hx])) h3 h4 (h₅ Ω sl hΓ fun x hx => hsl x (by simp [hx]))

open Classical in
private theorem slots_sound_indDF
    {ι'} {η : Head (ζ₀.snoc (.inductive ι)) (.inductive ι')} {s ls ps₁ ps₂ is₁ is₂}
    (ihps : ∀ p, SlotsSound E₀ I K Γ (ps₁ p) (ps₂ p) (((E₀.snoc (.inductive I)).get η).block.paramType ls ps₁ p))
    (ihis : ∀ i, SlotsSound E₀ I K Γ (is₁ i) (is₂ i) (((E₀.snoc (.inductive I)).get η).block.indexType ls s
      ps₁ is₁ i))
    (hr : K.allow η .indDF) :
    SlotsSound E₀ I K Γ (.ind η s ls ps₁ is₁) (.ind η s ls ps₂ is₂) (.sort ((E₀.snoc (.inductive I)).get
      η).block.level{ls}) := by
  obtain ⟨Sp, hPp, hBp⟩ := slotsSound_family ihps
  obtain ⟨Si, hPi, hBi⟩ := slotsSound_family ihis
  cases η with
  | here =>
    refine ⟨insert (.fam s ls) (Sp ∪ Si), fun x hx => ?_, fun Ω sl hΓ hsl => ?_⟩
    · rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hr
      · exact forall_mem_union hPp hPi x hx
    have hx := hsl (.fam s ls) (Finset.mem_insert_self _ _)
    have h := slot_apps_congr sl Ω hΓ hx (xs₁ := Fin.append ps₁ is₁) (xs₂ := Fin.append ps₂ is₂)
      (slotSpec_fam_get_subst E₀ I s ls ps₁ is₁) fun q => by
      refine Fin.addCases (m := ι.nparams) (n := ι.nindices s) (fun p => ?_) (fun i => ?_) q
      · simp only [Fin.append_left]
        exact hBp p Ω sl hΓ fun x hx => hsl x (by simp [hx])
      · simp only [Fin.append_right]
        exact hBi i Ω sl hΓ fun x hx => hsl x (by simp [hx])
    rw [slotInterp_ind_here, slotInterp_ind_here]
    exact h
  | there η₀ =>
    refine ⟨Sp ∪ Si, forall_mem_union hPp hPi, fun Ω sl hΓ hsl => ?_⟩
    have hB : ((E₀.snoc (.inductive I)).get (.there η₀)).block = (E₀.get η₀).block.map (.step .refl) :=
      Entry.block_map _ _
    have hps := fun p => hBp p Ω sl hΓ fun x hx => hsl x (by simp [hx])
    have his := fun i => hBi i Ω sl hΓ fun x hx => hsl x (by simp [hx])
    simp only [hB, slotInterp_paramType, slotInterp_indexType] at hps his
    have h := Defeq.indDF hps his
    simpa [slotInterp_ind_there, slotInterp_sort, hB, Inductive.map] using h

open Classical in
private theorem slots_sound_ctorDF
    {ι'} {η : Head (ζ₀.snoc (.inductive ι)) (.inductive ι')} {s c ls ps₁ ps₂ fds₁ fds₂ recFds₁ recFds₂}
    {fieldLevels : Fin (ι'.ctors s c).nfields → Level ℓ} {recFieldLevels : Fin (ι'.ctors s c).nrecFields →
    Level ℓ}
    (ihps : ∀ p, SlotsSound E₀ I K Γ (ps₁ p) (ps₂ p) (((E₀.snoc (.inductive I)).get η).block.paramType ls ps₁ p))
    (ihf : ∀ f, SlotsSound E₀ I K Γ (fds₁ f) (fds₂ f) (((((E₀.snoc (.inductive I)).get η).block.ctors s
      c).ordinary f).type{ls}.subst (Fin.append ps₁ fun previous : Fin f.val => fds₁ (previous.castLE
      f.isLt.le))))
    (ihr : ∀ f, SlotsSound E₀ I K Γ (recFds₁ f) (recFds₂ f) (((((E₀.snoc (.inductive I)).get η).block.ctors s
      c).recursive f).instantiatedType ((E₀.snoc (.inductive I)).get η).block η ls ps₁ (Fin.append ps₁ fds₁)))
    (ihft : ∀ f, SlotsSound E₀ I K Γ ((((E₀.snoc (.inductive I)).get η).block.ctors s c).ordinaryFieldExpr ls
      ps₁ fds₁ f) ((((E₀.snoc (.inductive I)).get η).block.ctors s c).ordinaryFieldExpr ls ps₂ fds₂ f) (.sort
      (fieldLevels f)))
    (ihrt : ∀ f, SlotsSound E₀ I K Γ ((((E₀.snoc (.inductive I)).get η).block.ctors s c).recursiveFieldExpr
      ((E₀.snoc (.inductive I)).get η).block η ls ps₁ fds₁ f) ((((E₀.snoc (.inductive I)).get η).block.ctors s
      c).recursiveFieldExpr ((E₀.snoc (.inductive I)).get η).block η ls ps₂ fds₂ f) (.sort (recFieldLevels
      f)))
    (iht : SlotsSound E₀ I K Γ (.ind η s ls ps₁ ((((E₀.snoc (.inductive I)).get η).block.ctors s
      c).targetIndex ls ps₁ fds₁)) (.ind η s ls ps₂ ((((E₀.snoc (.inductive I)).get η).block.ctors s
      c).targetIndex ls ps₂ fds₂)) (.sort ((E₀.snoc (.inductive I)).get η).block.level{ls}))
    (hr : K.allow η .ctorDF) :
    SlotsSound E₀ I K Γ (.ctor η s c ls ps₁ fds₁ recFds₁) (.ctor η s c ls ps₂ fds₂ recFds₂) (.ind η s ls ps₁
      ((((E₀.snoc (.inductive I)).get η).block.ctors s c).targetIndex ls ps₁ fds₁)) := by
  obtain ⟨Sp, hPp, hBp⟩ := slotsSound_family ihps
  obtain ⟨Sf, hPf, hBf⟩ := slotsSound_family ihf
  obtain ⟨Sr, hPr, hBr⟩ := slotsSound_family ihr
  cases η with
  | here =>
    refine ⟨insert (.ctor s c ls) (Sp ∪ Sf ∪ Sr), fun x hx => ?_, fun Ω sl hΓ hsl => ?_⟩
    · rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hr
      · exact forall_mem_union (forall_mem_union hPp hPf) hPr x hx
    have hx := hsl (.ctor s c ls) (Finset.mem_insert_self _ _)
    have h := slot_apps_congr sl Ω hΓ hx (xs₁ := Fin.append ps₁ (Fin.append fds₁ recFds₁))
      (xs₂ := Fin.append ps₂ (Fin.append fds₂ recFds₂))
      (slotSpec_ctor_get_subst E₀ I s c ls ps₁ fds₁ recFds₁) fun q => by
      refine Fin.addCases (m := ι.nparams) (fun p => ?_) (fun j => ?_) q
      · simp only [Fin.append_left]
        exact hBp p Ω sl hΓ fun x hx => hsl x (by simp [hx])
      · simp only [Fin.append_right]
        refine Fin.addCases (fun f => ?_) (fun r => ?_) j
        · simp only [Fin.append_left]
          exact hBf f Ω sl hΓ fun x hx => hsl x (by simp [hx])
        · simp only [Fin.append_right]
          exact hBr r Ω sl hΓ fun x hx => hsl x (by simp [hx])
    rw [slotSpec_ctor_ret_subst E₀ I s c ls ps₁ fds₁ recFds₁] at h
    rw [slotInterp_ctor_here, slotInterp_ctor_here]
    exact h
  | there η₀ =>
    obtain ⟨Sft, hPft, hBft⟩ := slotsSound_family ihft
    obtain ⟨Srt, hPrt, hBrt⟩ := slotsSound_family ihrt
    obtain ⟨St, hPt, hBt⟩ := iht
    refine ⟨Sp ∪ Sf ∪ Sr ∪ Sft ∪ Srt ∪ St, forall_mem_union (forall_mem_union (forall_mem_union
      (forall_mem_union (forall_mem_union hPp hPf) hPr) hPft) hPrt) hPt, fun Ω sl hΓ hsl => ?_⟩
    have hB : ((E₀.snoc (.inductive I)).get (.there η₀)).block = (E₀.get η₀).block.map (.step .refl) :=
      Entry.block_map _ _
    have hps := fun p => hBp p Ω sl hΓ fun x hx => hsl x (by simp [hx])
    have hf : ∀ f, E₀[Ω ++ slotInterpCtx Level.param sl Γ] ⊢ slotInterp Level.param sl (fds₁ f) ≡
        slotInterp Level.param sl (fds₂ f) : ((E₀.get η₀).block.ctors s c).ordinaryFieldExpr ls
          (fun q => slotInterp Level.param sl (ps₁ q)) (fun q => slotInterp Level.param sl (fds₁ q)) f := by
      intro f
      have h := hBf f Ω sl hΓ fun x hx => hsl x (by simp [hx])
      rw [← slotInterp_ordinaryFieldExpr, ← hB]
      exact h
    have hr : ∀ f, E₀[Ω ++ slotInterpCtx Level.param sl Γ] ⊢ slotInterp Level.param sl (recFds₁ f) ≡
        slotInterp Level.param sl (recFds₂ f) : ((E₀.get η₀).block.ctors s c).recursiveFieldExpr
          (E₀.get η₀).block η₀ ls (fun q => slotInterp Level.param sl (ps₁ q))
          (fun q => slotInterp Level.param sl (fds₁ q)) f := by
      intro f
      have h := hBr f Ω sl hΓ fun x hx => hsl x (by simp [hx])
      rw [← slotInterp_recursiveFieldExpr, ← hB]
      exact h
    have hft := fun f => hBft f Ω sl hΓ fun x hx => hsl x (by simp [hx])
    have hrt := fun f => hBrt f Ω sl hΓ fun x hx => hsl x (by simp [hx])
    have ht := hBt Ω sl hΓ fun x hx => hsl x (by simp [hx])
    simp only [hB, slotInterp_paramType] at hps
    simp only [hB, slotInterp_ordinaryFieldExpr, slotInterp_recursiveFieldExpr] at hft hrt
    simp only [slotInterp_ind_there, slotInterp_sort, hB, slotInterp_targetIndex] at ht
    have h := Defeq.ctorDF hps hf hr hft hrt ht
    simp only [slotInterp_ctor_there, slotInterp_ind_there, hB, slotInterp_targetIndex]
    exact h

open Classical in
private theorem slots_sound_recrDF
    {ι'} {η : Head (ζ₀.snoc (.inductive ι)) (.inductive ι')} {s : ι'.SortIdx}
    {ls l ps₁ ps₂ ms₁ ms₂ mins₁ mins₂ is₁ is₂ maj₁ maj₂}
    (hal : ((E₀.snoc (.inductive I)).get η).block.RecAllowed ls l)
    (ihps : ∀ p, SlotsSound E₀ I K Γ (ps₁ p) (ps₂ p) (((E₀.snoc (.inductive I)).get η).block.paramType ls ps₁ p))
    (ihms : ∀ t, SlotsSound E₀ I K Γ (ms₁ t) (ms₂ t) ((E₀.snoc (.inductive I)).allMotiveType η ls ps₁ l t))
    (ihmins : ∀ t c, SlotsSound E₀ I K Γ (mins₁ t c) (mins₂ t c) ((E₀.snoc (.inductive I)).allCaseFnType η ls ps₁ ms₁ t c))
    (ihis : ∀ i, SlotsSound E₀ I K Γ (is₁ i) (is₂ i) ((E₀.snoc (.inductive I)).allIndexType η ls s ps₁ is₁ i))
    (ihmaj : SlotsSound E₀ I K Γ maj₁ maj₂ (((E₀.snoc (.inductive I)).get η).block.sortType η s ls ps₁ is₁))
    (ihres : SlotsSound E₀ I K Γ (Inductive.motiveResult (ms₁ s) is₁ maj₁) (Inductive.motiveResult (ms₂ s) is₂ maj₂) (.sort l))
    (hr : K.allow η .recrDF) :
    SlotsSound E₀ I K Γ (.recr η s ls l ps₁ ms₁ mins₁ is₁ maj₁) (.recr η s ls l ps₂ ms₂ mins₂ is₂ maj₂)
      (Inductive.motiveResult (ms₁ s) is₁ maj₁) := by
  obtain ⟨Sp, hPp, hBp⟩ := slotsSound_family ihps
  obtain ⟨Sm, hPm, hBm⟩ := slotsSound_family ihms
  obtain ⟨Sc, hPc, hBc⟩ := slotsSound_family (α := (t : ι'.SortIdx) × Fin (ι'.allNctors t))
    (fun x => ihmins x.1 x.2)
  obtain ⟨Si, hPi, hBi⟩ := slotsSound_family ihis
  obtain ⟨Sj, hPj, hBj⟩ := ihmaj
  obtain ⟨Sr, hPr, hBr⟩ := ihres
  have hall := forall_mem_union (forall_mem_union (forall_mem_union (forall_mem_union hPp hPm) hPc) hPi) hPj
  cases η with
  | here =>
    refine ⟨insert (.recr s ls l) (Sp ∪ Sm ∪ Sc ∪ Si ∪ Sj), fun x hx => ?_, fun Ω sl hΓ hsl => ?_⟩
    · rcases Finset.mem_insert.mp hx with rfl | hx
      · exact ⟨hr, (Inductive.recAllowed_map I (.step .refl) ls l).mp hal⟩
      · exact hall x hx
    have hx := hsl (.recr s ls l) (Finset.mem_insert_self _ _)
    have h := slot_apps_congr sl Ω hΓ hx (xs₁ := Inductive.recrSubst ps₁ ms₁ mins₁ is₁ maj₁)
      (xs₂ := Inductive.recrSubst ps₂ ms₂ mins₂ is₂ maj₂) (fun q => rfl) fun q => by
      obtain ⟨b, rfl⟩ := IndSig.RecrBinder.resolve_surjective q
      change E₀[Ω ++ slotInterpCtx Level.param sl Γ] ⊢ _ ≡ _ : slotInterp Level.param sl
        ((Ctx.get b.resolve ((E₀.snoc (.inductive I)).allRecrTele .here s ls l)).subst
          (Inductive.recrSubst ps₁ ms₁ mins₁ is₁ maj₁))
      rw [Env.allRecrTele_get_subst]
      cases b with
      | param p =>
        rw [Inductive.recrSubst_param, Inductive.recrSubst_param]
        exact hBp p Ω sl hΓ fun x hx => hsl x (by simp [hx])
      | motive t =>
        rw [Inductive.recrSubst_motive, Inductive.recrSubst_motive]
        exact hBm t Ω sl hΓ fun x hx => hsl x (by simp [hx])
      | case t c =>
        rw [Inductive.recrSubst_case, Inductive.recrSubst_case]
        exact hBc ⟨t, c⟩ Ω sl hΓ fun x hx => hsl x (by simp [hx])
      | index i =>
        rw [Inductive.recrSubst_index, Inductive.recrSubst_index]
        exact hBi i Ω sl hΓ fun x hx => hsl x (by simp [hx])
      | major =>
        rw [Inductive.recrSubst_major, Inductive.recrSubst_major]
        exact hBj Ω sl hΓ fun x hx => hsl x (by simp [hx])
    have hret : Expr.subst (m := (slotSpec E₀ I (.recr s ls l)).arity)
        (Inductive.recrSubst ps₁ ms₁ mins₁ is₁ maj₁) (slotSpec E₀ I (.recr s ls l)).ret =
        Inductive.motiveResult (ms₁ s) is₁ maj₁ := IndSig.recrBody_subst ps₁ ms₁ mins₁ is₁ maj₁
    rw [hret] at h
    simp only [slotInterp_recr_here, recrSubst_slotInterp]
    exact h
  | there η₀ =>
    refine ⟨Sp ∪ Sm ∪ Sc ∪ Si ∪ Sj ∪ Sr, forall_mem_union hall hPr, fun Ω sl hΓ hsl => ?_⟩
    have hB : ((E₀.snoc (.inductive I)).get (.there η₀)).block = (E₀.get η₀).block.map (.step .refl) :=
      Entry.block_map _ _
    have hT := fun b => slotInterp_recrBinderType sl E₀ I η₀ ls l ps₁ ms₁ mins₁ is₁ maj₁ b
    have hps : ∀ p, E₀[Ω ++ slotInterpCtx Level.param sl Γ] ⊢ slotInterp Level.param sl (ps₁ p) ≡
        slotInterp Level.param sl (ps₂ p) :
          (E₀.get η₀).block.paramType ls (fun q => slotInterp Level.param sl (ps₁ q)) p := fun p => by
      have h := hBp p Ω sl hΓ fun x hx => hsl x (by simp only [Finset.mem_union, hx, true_or])
      have e := hT (.param p)
      simp only [Env.recrBinderType] at e
      rw [e] at h
      exact h
    have hms : ∀ t, E₀[Ω ++ slotInterpCtx Level.param sl Γ] ⊢ slotInterp Level.param sl (ms₁ t) ≡
        slotInterp Level.param sl (ms₂ t) :
          E₀.allMotiveType η₀ ls (fun q => slotInterp Level.param sl (ps₁ q)) l t := fun t => by
      have h := hBm t Ω sl hΓ fun x hx => hsl x (by simp only [Finset.mem_union, hx, true_or, or_true])
      have e := hT (.motive t)
      simp only [Env.recrBinderType] at e
      rw [e] at h
      exact h
    have hmins : ∀ t c, E₀[Ω ++ slotInterpCtx Level.param sl Γ] ⊢ slotInterp Level.param sl (mins₁ t c) ≡
        slotInterp Level.param sl (mins₂ t c) :
          E₀.allCaseFnType η₀ ls (fun q => slotInterp Level.param sl (ps₁ q))
            (fun u => slotInterp Level.param sl (ms₁ u)) t c := fun t c => by
      have h := hBc ⟨t, c⟩ Ω sl hΓ fun x hx => hsl x (by simp only [Finset.mem_union, hx, true_or, or_true])
      have e := hT (.case t c)
      simp only [Env.recrBinderType] at e
      rw [e] at h
      exact h
    have his : ∀ i, E₀[Ω ++ slotInterpCtx Level.param sl Γ] ⊢ slotInterp Level.param sl (is₁ i) ≡
        slotInterp Level.param sl (is₂ i) :
          E₀.allIndexType η₀ ls s (fun q => slotInterp Level.param sl (ps₁ q))
            (fun j => slotInterp Level.param sl (is₁ j)) i := fun i => by
      have h := hBi i Ω sl hΓ fun x hx => hsl x (by simp only [Finset.mem_union, hx, true_or, or_true])
      have e := hT (.index i)
      simp only [Env.recrBinderType] at e
      rw [e] at h
      exact h
    have hmaj : E₀[Ω ++ slotInterpCtx Level.param sl Γ] ⊢ slotInterp Level.param sl maj₁ ≡
        slotInterp Level.param sl maj₂ : (E₀.get η₀).block.sortType η₀ s ls
          (fun q => slotInterp Level.param sl (ps₁ q)) (fun j => slotInterp Level.param sl (is₁ j)) := by
      have h := hBj Ω sl hΓ fun x hx => hsl x (by simp only [Finset.mem_union, hx, true_or, or_true])
      have e := hT .major
      simp only [Env.recrBinderType] at e
      rw [e] at h
      exact h
    have hres := hBr Ω sl hΓ fun x hx => hsl x (by simp only [Finset.mem_union, hx, or_true])
    simp only [slotInterp_motiveResult, slotInterp_sort] at hres
    have hal' : (E₀.get η₀).block.RecAllowed ls l := by
      rw [hB] at hal; exact (Inductive.recAllowed_map _ _ _ _).mp hal
    have h := Defeq.recrDF hal' hps hms hmins his hmaj hres
    simp only [slotInterp_recr_there, slotInterp_motiveResult]
    exact h

open Classical in
private theorem slots_sound_quotLiftDF
    {η : Head (ζ₀.snoc (.inductive ι)) .quot} {l₁ l₂ α₁ α₂ r₁ r₂ β₁ β₂ f₁ f₂ h₁ h₂ a₁ a₂}
    (ihα : SlotsSound E₀ I K Γ α₁ α₂ (.sort l₁))
    (ihr : SlotsSound E₀ I K Γ r₁ r₂ (Quot.relType α₁))
    (ihβ : SlotsSound E₀ I K Γ β₁ β₂ (.sort l₂))
    (ihf : SlotsSound E₀ I K Γ f₁ f₂ (.forallE α₁ β₁.wk))
    (ihh : SlotsSound E₀ I K Γ h₁ h₂ (Quot.compatType ((E₀.snoc (.inductive I)).get η).eqHead l₂ α₁ r₁ β₁ f₁))
    (iha : SlotsSound E₀ I K Γ a₁ a₂ (.quot η l₁ α₁ r₁)) :
    SlotsSound E₀ I K Γ (.quotLift η l₁ l₂ α₁ r₁ β₁ f₁ h₁ a₁) (.quotLift η l₁ l₂ α₂ r₂ β₂ f₂ h₂ a₂) β₁ := by
  cases η with
  | there η₀ =>
    obtain ⟨S₁, hP₁, g₁⟩ := ihα
    obtain ⟨S₂, hP₂, g₂⟩ := ihr
    obtain ⟨S₃, hP₃, g₃⟩ := ihβ
    obtain ⟨S₄, hP₄, g₄⟩ := ihf
    obtain ⟨S₅, hP₅, g₅⟩ := ihh
    obtain ⟨S₆, hP₆, g₆⟩ := iha
    refine ⟨S₁ ∪ S₂ ∪ S₃ ∪ S₄ ∪ S₅ ∪ S₆, forall_mem_union (forall_mem_union (forall_mem_union
      (forall_mem_union (forall_mem_union hP₁ hP₂) hP₃) hP₄) hP₅) hP₆, fun Ω sl hΓ hsl => ?_⟩
    have hα := g₁ Ω sl hΓ fun x hx => hsl x (by simp [hx])
    have hr' := g₂ Ω sl hΓ fun x hx => hsl x (by simp [hx])
    have hβ := g₃ Ω sl hΓ fun x hx => hsl x (by simp [hx])
    have hf := g₄ Ω sl hΓ fun x hx => hsl x (by simp [hx])
    have hh := g₅ Ω sl hΓ fun x hx => hsl x (by simp [hx])
    have ha := g₆ Ω sl hΓ fun x hx => hsl x (by simp [hx])
    simp only [snoc_eqHead, slotInterp_compatType] at hh
    simp only [slotInterp_relType] at hr'
    simp only [slotInterp_quotLift_there, slotInterp_quot_there, slotInterp_forallE, slotInterp_sort,
      slotInterp_wk] at hα hβ hf ha ⊢
    exact .quotLiftDF hα hr' hβ hf hh ha

open Classical in
private theorem slots_sound_quotIndDF
    {η : Head (ζ₀.snoc (.inductive ι)) .quot} {l α₁ α₂ r₁ r₂ β₁ β₂ f₁ f₂ a₁ a₂}
    (ihα : SlotsSound E₀ I K Γ α₁ α₂ (.sort l))
    (ihr : SlotsSound E₀ I K Γ r₁ r₂ (Quot.relType α₁))
    (ihβ : SlotsSound E₀ I K Γ β₁ β₂ (Quot.motiveType η l α₁ r₁))
    (ihf : SlotsSound E₀ I K Γ f₁ f₂ (Quot.minorType η l α₁ r₁ β₁))
    (iha : SlotsSound E₀ I K Γ a₁ a₂ (.quot η l α₁ r₁))
    (ihres : SlotsSound E₀ I K Γ (.app β₁ a₁) (.app β₂ a₂) .prop) :
    SlotsSound E₀ I K Γ (.quotInd η l α₁ r₁ β₁ f₁ a₁) (.quotInd η l α₂ r₂ β₂ f₂ a₂) (.app β₁ a₁) := by
  cases η with
  | there η₀ =>
    obtain ⟨S₁, hP₁, g₁⟩ := ihα
    obtain ⟨S₂, hP₂, g₂⟩ := ihr
    obtain ⟨S₃, hP₃, g₃⟩ := ihβ
    obtain ⟨S₄, hP₄, g₄⟩ := ihf
    obtain ⟨S₅, hP₅, g₅⟩ := iha
    obtain ⟨S₆, hP₆, g₆⟩ := ihres
    refine ⟨S₁ ∪ S₂ ∪ S₃ ∪ S₄ ∪ S₅ ∪ S₆, forall_mem_union (forall_mem_union (forall_mem_union
      (forall_mem_union (forall_mem_union hP₁ hP₂) hP₃) hP₄) hP₅) hP₆, fun Ω sl hΓ hsl => ?_⟩
    have hα := g₁ Ω sl hΓ fun x hx => hsl x (by simp [hx])
    have hr' := g₂ Ω sl hΓ fun x hx => hsl x (by simp [hx])
    have hβ := g₃ Ω sl hΓ fun x hx => hsl x (by simp [hx])
    have hf := g₄ Ω sl hΓ fun x hx => hsl x (by simp [hx])
    have ha := g₅ Ω sl hΓ fun x hx => hsl x (by simp [hx])
    have hres := g₆ Ω sl hΓ fun x hx => hsl x (by simp [hx])
    simp only [slotInterp_motiveType, slotInterp_minorType] at hβ hf
    simp only [slotInterp_relType] at hr'
    simp only [slotInterp_quotInd_there, slotInterp_quot_there, slotInterp_app, slotInterp_sort] at hα ha hres ⊢
    exact .quotIndDF hα hr' hβ hf ha hres

open Classical in
private theorem slots_sound_quotIota
    {η : Head (ζ₀.snoc (.inductive ι)) .quot} {l₁ l₂ α r β f h a}
    (ihα : SlotsSound E₀ I K Γ α α (.sort l₁))
    (ihr : SlotsSound E₀ I K Γ r r (Quot.relType α))
    (ihβ : SlotsSound E₀ I K Γ β β (.sort l₂))
    (ihf : SlotsSound E₀ I K Γ f f (.forallE α β.wk))
    (ihh : SlotsSound E₀ I K Γ h h (Quot.compatType ((E₀.snoc (.inductive I)).get η).eqHead l₂ α r β f))
    (iha : SlotsSound E₀ I K Γ a a α)
    (ihl : SlotsSound E₀ I K Γ (.quotLift η l₁ l₂ α r β f h (.quotMk η l₁ α r a))
      (.quotLift η l₁ l₂ α r β f h (.quotMk η l₁ α r a)) β)
    (ihrhs : SlotsSound E₀ I K Γ (.app f a) (.app f a) β) :
    SlotsSound E₀ I K Γ (.quotLift η l₁ l₂ α r β f h (.quotMk η l₁ α r a)) (.app f a) β := by
  cases η with
  | there η₀ =>
    obtain ⟨S₁, hP₁, g₁⟩ := ihα
    obtain ⟨S₂, hP₂, g₂⟩ := ihr
    obtain ⟨S₃, hP₃, g₃⟩ := ihβ
    obtain ⟨S₄, hP₄, g₄⟩ := ihf
    obtain ⟨S₅, hP₅, g₅⟩ := ihh
    obtain ⟨S₆, hP₆, g₆⟩ := iha
    obtain ⟨S₇, hP₇, g₇⟩ := ihl
    obtain ⟨S₈, hP₈, g₈⟩ := ihrhs
    refine ⟨S₁ ∪ S₂ ∪ S₃ ∪ S₄ ∪ S₅ ∪ S₆ ∪ S₇ ∪ S₈, forall_mem_union (forall_mem_union (forall_mem_union
      (forall_mem_union (forall_mem_union (forall_mem_union (forall_mem_union hP₁ hP₂) hP₃) hP₄) hP₅) hP₆) hP₇)
      hP₈, fun Ω sl hΓ hsl => ?_⟩
    have hα := g₁ Ω sl hΓ fun x hx => hsl x (by simp only [Finset.mem_union, hx, true_or])
    have hr' := g₂ Ω sl hΓ fun x hx => hsl x (by simp only [Finset.mem_union, hx, true_or, or_true])
    have hβ := g₃ Ω sl hΓ fun x hx => hsl x (by simp only [Finset.mem_union, hx, true_or, or_true])
    have hf := g₄ Ω sl hΓ fun x hx => hsl x (by simp only [Finset.mem_union, hx, true_or, or_true])
    have hh := g₅ Ω sl hΓ fun x hx => hsl x (by simp only [Finset.mem_union, hx, true_or, or_true])
    have ha := g₆ Ω sl hΓ fun x hx => hsl x (by simp only [Finset.mem_union, hx, true_or, or_true])
    have hl := g₇ Ω sl hΓ fun x hx => hsl x (by simp only [Finset.mem_union, hx, true_or, or_true])
    have hrhs := g₈ Ω sl hΓ fun x hx => hsl x (by simp only [Finset.mem_union, hx, or_true])
    simp only [snoc_eqHead, slotInterp_compatType] at hh
    simp only [slotInterp_relType] at hr'
    simp only [slotInterp_quotLift_there, slotInterp_quotMk_there, slotInterp_app, slotInterp_forallE,
      slotInterp_sort, slotInterp_wk] at hα hβ hf ha hl hrhs ⊢
    exact .quotIota hα hr' hβ hf hh ha hl hrhs

end

open Classical in
/-- L1: a judgment of the extension at a rule set allowing only formation rules at the new head reads in the
predecessor behind any slot context typing a finite set of slots, each permitted at the rule set. -/
theorem slots_sound {E₀ : Env ζ₀} {I : Inductive ζ₀ ι}
    {K : HeadRuleSet (ζ₀.snoc (.inductive ι))}
    (hK : ∀ k, K.allow .here k → k = .indDF ∨ k = .ctorDF ∨ k = .recrDF)
    {n : Nat} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n} {e₁ e₂ t : Expr (ζ₀.snoc (.inductive ι)) ℓ n}
    (h : (E₀.snoc (.inductive I))[Γ] ⊢[K] e₁ ≡ e₂ : t) : SlotsSound E₀ I K Γ e₁ e₂ t := by
  induction h with
  | var _ ih =>
    obtain ⟨S, hP, hB⟩ := ih
    refine ⟨S, hP, fun Ω sl hΓ hsl => ?_⟩
    have h := hB Ω sl hΓ hsl
    rw [← slotInterpCtx_get] at h ⊢
    exact .var h
  | symm _ ih =>
    obtain ⟨S, hP, hB⟩ := ih
    exact ⟨S, hP, fun Ω sl hΓ hsl => (hB Ω sl hΓ hsl).symm⟩
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨S₁, hP₁, hB₁⟩ := ih₁
    obtain ⟨S₂, hP₂, hB₂⟩ := ih₂
    refine ⟨S₁ ∪ S₂, fun x hx => (Finset.mem_union.mp hx).elim (hP₁ x) (hP₂ x), fun Ω sl hΓ hsl => ?_⟩
    exact (hB₁ Ω sl hΓ fun x hx => hsl x (Finset.mem_union_left _ hx)).trans
      (hB₂ Ω sl hΓ fun x hx => hsl x (Finset.mem_union_right _ hx))
  | sortDF =>
    refine ⟨∅, by simp, fun Ω sl _ _ => ?_⟩
    simp only [slotInterp_sort]
    exact .sortDF
  | appDF _ _ _ _ _ iht iht' ihf iha ihr =>
    exact slots_sound_appDF iht iht' ihf iha ihr
  | lamDF _ _ _ _ _ iht iht' iht₂' ihe ihe' =>
    exact slots_sound_lamDF iht iht' iht₂' ihe ihe'
  | forallEDF _ _ _ iht ih₁ ih₂ =>
    exact slots_sound_forallEDF iht ih₁ ih₂
  | defeqDF _ _ iht ihe =>
    obtain ⟨S₁, hP₁, h₁⟩ := iht
    obtain ⟨S₂, hP₂, h₂⟩ := ihe
    refine ⟨S₁ ∪ S₂, forall_mem_union hP₁ hP₂, fun Ω sl hΓ hsl => ?_⟩
    exact .defeqDF (h₁ Ω sl hΓ fun x hx => hsl x (by simp [hx])) (h₂ Ω sl hΓ fun x hx => hsl x (by simp [hx]))
  | beta _ _ _ _ _ _ iht iht' ihe' ihe iht'e ihee =>
    exact slots_sound_beta iht iht' ihe' ihe iht'e ihee
  | zeta _ _ _ _ iht ihv ihr ihe =>
    exact slots_sound_zeta iht ihv ihr ihe
  | eta _ _ _ _ _ iht iht' ihtw ihew ihe =>
    exact slots_sound_eta iht iht' ihtw ihew ihe
  | proofIrrel _ _ _ ihp ih₁ ih₂ =>
    obtain ⟨S₁, hP₁, h₁⟩ := ihp
    obtain ⟨S₂, hP₂, h₂⟩ := ih₁
    obtain ⟨S₃, hP₃, h₃⟩ := ih₂
    refine ⟨S₁ ∪ S₂ ∪ S₃, forall_mem_union (forall_mem_union hP₁ hP₂) hP₃, fun Ω sl hΓ hsl => ?_⟩
    have hp := h₁ Ω sl hΓ fun x hx => hsl x (by simp [hx])
    simp only [slotInterp_sort] at hp
    exact .proofIrrel hp (h₂ Ω sl hΓ fun x hx => hsl x (by simp [hx])) (h₃ Ω sl hΓ fun x hx => hsl x (by simp [hx]))
  | @indDF n Γ ι' η s ls ps₁ ps₂ is₁ is₂ _ _ hr ihps ihis =>
    exact slots_sound_indDF ihps ihis hr
  | @ctorDF n Γ ι' η s c ls ps₁ ps₂ fds₁ fds₂ recFds₁ recFds₂ _ _ _ _ _ _ _ _ hr ihps ihf ihr ihft ihrt iht =>
    exact slots_sound_ctorDF ihps ihf ihr ihft ihrt iht hr
  | @recrDF n Γ ι' η s ls l ps₁ ps₂ ms₁ ms₂ mins₁ mins₂ is₁ is₂ maj₁ maj₂ hal _ _ _ _ _ _ hr ihps ihms ihmins ihis
      ihmaj ihres =>
    exact slots_sound_recrDF hal ihps ihms ihmins ihis ihmaj ihres hr
  | @constDF n nlevels kind Γ η ls l _ hr ih =>
    cases η with
    | there η₀ =>
      obtain ⟨S, hP, hB⟩ := ih
      refine ⟨S, hP, fun Ω sl hΓ hsl => ?_⟩
      have h := hB Ω sl hΓ hsl
      simp only [snoc_constType, ← Expr.map_instL, slotInterp_wkClosed_map, slotInterp_const_there,
        slotInterp_sort] at h ⊢
      exact .constDF h
  | @delta n nlevels Γ η ls u _ _ hr iht ihv =>
    cases η with
    | there η₀ =>
      obtain ⟨S₁, hP₁, h₁⟩ := iht
      obtain ⟨S₂, hP₂, h₂⟩ := ihv
      refine ⟨S₁ ∪ S₂, forall_mem_union hP₁ hP₂, fun Ω sl hΓ hsl => ?_⟩
      have ht := h₁ Ω sl hΓ fun x hx => hsl x (by simp [hx])
      have hv := h₂ Ω sl hΓ fun x hx => hsl x (by simp [hx])
      simp only [snoc_constType, snoc_defValue, ← Expr.map_instL, slotInterp_wkClosed_map, slotInterp_const_there,
        slotInterp_sort] at ht hv ⊢
      exact .delta ht hv
  | @quotDF n Γ η l α₁ α₂ r₁ r₂ _ _ hr ihα ihr =>
    cases η with
    | there η₀ =>
      obtain ⟨S₁, hP₁, h₁⟩ := ihα
      obtain ⟨S₂, hP₂, h₂⟩ := ihr
      refine ⟨S₁ ∪ S₂, forall_mem_union hP₁ hP₂, fun Ω sl hΓ hsl => ?_⟩
      have hα := h₁ Ω sl hΓ fun x hx => hsl x (by simp [hx])
      have hr' := h₂ Ω sl hΓ fun x hx => hsl x (by simp [hx])
      simp only [slotInterp_relType] at hr'
      simp only [slotInterp_quot_there, slotInterp_sort] at hα ⊢
      exact .quotDF hα hr'
  | @quotMkDF n Γ η l α₁ α₂ r₁ r₂ a₁ a₂ _ _ _ hr ihα ihr iha =>
    cases η with
    | there η₀ =>
      obtain ⟨S₁, hP₁, h₁⟩ := ihα
      obtain ⟨S₂, hP₂, h₂⟩ := ihr
      obtain ⟨S₃, hP₃, h₃⟩ := iha
      refine ⟨S₁ ∪ S₂ ∪ S₃, forall_mem_union (forall_mem_union hP₁ hP₂) hP₃, fun Ω sl hΓ hsl => ?_⟩
      have hα := h₁ Ω sl hΓ fun x hx => hsl x (by simp [hx])
      have hr' := h₂ Ω sl hΓ fun x hx => hsl x (by simp [hx])
      have ha := h₃ Ω sl hΓ fun x hx => hsl x (by simp [hx])
      simp only [slotInterp_relType] at hr'
      simp only [slotInterp_quotMk_there, slotInterp_quot_there, slotInterp_sort] at hα ⊢
      exact .quotMkDF hα hr' ha
  | @quotLiftDF n Γ η l₁ l₂ α₁ α₂ r₁ r₂ β₁ β₂ f₁ f₂ h₁ h₂ a₁ a₂ _ _ _ _ _ _ _ ihα ihr ihβ ihf ihh iha =>
    exact slots_sound_quotLiftDF ihα ihr ihβ ihf ihh iha
  | @quotIndDF n Γ η l α₁ α₂ r₁ r₂ β₁ β₂ f₁ f₂ a₁ a₂ _ _ _ _ _ _ _ ihα ihr ihβ ihf iha ihres =>
    exact slots_sound_quotIndDF ihα ihr ihβ ihf iha ihres
  | @quotIota n Γ η l₁ l₂ α r β f h a _ _ _ _ _ _ _ _ _ ihα ihr ihβ ihf ihh iha ihl ihrhs =>
    exact slots_sound_quotIota ihα ihr ihβ ihf ihh iha ihl ihrhs
  | @etaStruct n Γ ι' η s c ls ps is maj hs _ _ _ hr ihps ihmaj ihre =>
    cases η with
    | here => exact absurd (hK _ hr) (by simp)
    | there η₀ =>
      obtain ⟨Sp, hPp, hBp⟩ := slotsSound_family ihps
      obtain ⟨S₁, hP₁, g₁⟩ := ihmaj
      obtain ⟨S₂, hP₂, g₂⟩ := ihre
      refine ⟨Sp ∪ S₁ ∪ S₂, forall_mem_union (forall_mem_union hPp hP₁) hP₂, fun Ω sl hΓ hsl => ?_⟩
      have hB : ((E₀.snoc (.inductive I)).get (.there η₀)).block = (E₀.get η₀).block.map (.step .refl) :=
        Entry.block_map _ _
      have hps := fun p => hBp p Ω sl hΓ fun x hx => hsl x (by simp [hx])
      have hmaj := g₁ Ω sl hΓ fun x hx => hsl x (by simp [hx])
      have hre := g₂ Ω sl hΓ fun x hx => hsl x (by simp [hx])
      simp only [hB, slotInterp_paramType] at hps
      rw [slotInterp_rebuildTerm sl _ ls ps hB] at hre ⊢
      simp only [slotInterp_ind_there] at hmaj hre ⊢
      exact .etaStruct _ hps hmaj hre
  | @iota n Γ ι' η s c ls u ps ms mins fds recFds hal _ _ _ _ _ _ _ _ hr ihps ihms ihmins ihf ihr iht ihl ihra =>
    cases η with
    | here => exact absurd (hK _ hr) (by simp)
    | there η₀ => exact slots_sound_iota hal ihps ihms ihmins ihf ihr iht ihl ihra
  | @auxIota n Γ ι' η a c ls u ps ms mins fds recFds hal _ _ _ _ _ _ _ _ hr ihps ihms ihmins ihf ihr iht ihl ihra =>
    cases η with
    | here => exact absurd (hK _ hr) (by simp)
    | there η₀ => exact slots_sound_auxIota hal ihps ihms ihmins ihf ihr iht ihl ihra

end Leap.SessionTheory
