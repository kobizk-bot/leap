import Layered.Nbe.Sound.MetaleanHelpers
import LeapRefinement.Terms.Arena
import LeapRefinement.Terms.Subst

/-!
# Weakening and Renaming `ExprDenotes` Contexts

`exprDenotes_rename_ctx` transports an `ExprDenotes` + `ExprProjTeleOK` reading with no loose bound
variables along a renaming of its local telescope that commutes with the let substitutions.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Metalean CategoryTheory
open Metalean.Checker.Value
open Leap.EndStatement
open Leap.Refinement.Terms
open Layered.Nbe

namespace Layered.Check

theorem exprProjTeleOK_proj_inv {ζ : Sigs} {E : Env ζ}
    {pre : punitEnv.as ⟶ E.as} {B : BindingTable E pre}
    {nodes : Nat → Option expr_ast.Node}
    {ι : IndSig} {η : Head ζ (.inductive ι)} {ℓ n : Nat}
    {e owner idx s : U32} {s' : Expr ζ ℓ n}
    {occ : Occurrence} {sSort : Fin ι.nsorts} {c : Fin (ι.nctors sSort)}
    {hi : IsEmpty (Fin (ι.nindices sSort))}
    {ls : Fin ι.nlevels → Level ℓ} {v : Level ℓ}
    {ps_raw : Fin ι.nparams → Expr ζ ℓ n}
    {fieldIdx : Fin (ι.ctors sSort c).nfields ⊕ Fin (ι.ctors sSort c).nrecFields}
    {dec : IndBlockDecor E η}
    (hc : nodes e.val = some (.Proj owner idx s))
    (hres : B.resolve owner = some occ) (hco : B.coord occ = some (.ind η sSort))
    (hdec : B.indDecor η = some dec)
    (hpt : ExprProjTeleOK E B nodes e
      (Metalean.Checker.Value.canonicalProjTerm E η (Head.here.map pre.sigs)
        sSort c hi ls v ps_raw fieldIdx s')) :
    ExprProjTeleOK E B nodes s s' ∧
    PropProjTelescopeOK E (pre := pre) η sSort c hi ls dec idx.val := by
  generalize hX : Metalean.Checker.Value.canonicalProjTerm E η (Head.here.map pre.sigs)
    sSort c hi ls v ps_raw fieldIdx s' = X at hpt
  cases hpt with
  | proj hcp hres2 hco2 hdec2 huniq2 _ _ hps hptok =>
    rw [hc] at hcp; cases hcp
    rw [hres] at hres2; cases hres2
    rw [hco] at hco2; cases hco2
    rw [hdec] at hdec2; cases hdec2
    have hcEq := huniq2 c; subst hcEq
    have hhiEq := Subsingleton.elim ‹IsEmpty (Fin (ι.nindices sSort))› hi; subst hhiEq
    unfold Metalean.Checker.Value.canonicalProjTerm Metalean.Checker.Value.derivedProjTerm at hX
    injection hX with _ _ _ _ hls _ _ _ _ _ hsEq
    subst hls; subst hsEq
    exact ⟨hps, hptok⟩
  | _ => rw [hc] at *; simp_all


/-- Every denoted raw term has `maxBound` bounded by the telescope width `n`. -/
theorem exprDenotes_maxBound_le {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ}
    {pre : punitEnv.as ⟶ E.as} {B : BindingTable E pre}
    {nodes : Nat → Option expr_ast.Node} {levels : Nat → Option level_ast.Univ}
    {ps : List U32} {hnodup : ps.Nodup}
    {n m : Nat} {Ξ : Leap.EndStatement.LocalContext ζ ps.length n m} {φ : U32 → Option (Var n)}
    {e : U32} {e' : Expr ζ ps.length n}
    (hd : ExprDenotes E K B nodes levels ps hnodup Ξ φ e e') :
    ∀ {r : RawTerm}, RawTermDenotes nodes e r → r.maxBound ≤ n := by
  induction hd with
  | bound hlt hc =>
    intro r hr; cases hr with
    | bound hc' => rw [hc] at hc'; cases hc'; simpa [RawTerm.maxBound] using hlt
    | _ => simp_all
  | free hc _ =>
    intro r hr; cases hr with
    | free hc' => rw [hc] at hc'; cases hc'; simp [RawTerm.maxBound]
    | _ => simp_all
  | sort hc _ =>
    intro r hr; cases hr with
    | sort hc' => rw [hc] at hc'; cases hc'; simp [RawTerm.maxBound]
    | _ => simp_all
  | const hc _ _ _ _ =>
    intro r hr; cases hr with
    | const hc' => rw [hc] at hc'; cases hc'; simp [RawTerm.maxBound]
    | _ => simp_all
  | natLit hc _ =>
    intro r hr; cases hr with
    | natLit hc' => rw [hc] at hc'; cases hc'; simp [RawTerm.maxBound]
    | _ => simp_all
  | strLit hc _ =>
    intro r hr; cases hr with
    | strLit hc' => rw [hc] at hc'; cases hc'; simp [RawTerm.maxBound]
    | _ => simp_all
  | app hc _ _ ihf iha =>
    intro r hr; cases hr with
    | app hc' hrf hra =>
      rw [hc] at hc'; cases hc'
      simp only [RawTerm.maxBound, Nat.max_le]
      exact ⟨ihf hrf, iha hra⟩
    | _ => simp_all
  | lam hc _ _ iht ihb =>
    intro r hr; cases hr with
    | lam hc' hrt hrb =>
      rw [hc] at hc'; cases hc'
      simp only [RawTerm.maxBound, Nat.max_le]
      exact ⟨iht hrt, Nat.sub_le_of_le_add (ihb hrb)⟩
    | _ => simp_all
  | pi hc _ _ iht ihb =>
    intro r hr; cases hr with
    | pi hc' hrt hrb =>
      rw [hc] at hc'; cases hc'
      simp only [RawTerm.maxBound, Nat.max_le]
      exact ⟨iht hrt, Nat.sub_le_of_le_add (ihb hrb)⟩
    | _ => simp_all
  | letE hc _ _ _ iht ihv ihb =>
    intro r hr; cases hr with
    | letE hc' hrt hrv hrb =>
      rw [hc] at hc'; cases hc'
      simp only [RawTerm.maxBound, Nat.max_le]
      exact ⟨iht hrt, ihv hrv, Nat.sub_le_of_le_add (ihb hrb)⟩
    | _ => simp_all
  | proj hc _ _ _ _ _ _ _ _ _ _ ihs =>
    intro r hr; cases hr with
    | proj hc' hrs =>
      rw [hc] at hc'; cases hc'
      simpa [RawTerm.maxBound] using ihs hrs
    | _ => simp_all


theorem rawTermDenotes_bound_inv {nodes : Nat → Option expr_ast.Node} {e idx : U32} {r : RawTerm}
    (hc : nodes e.val = some (.Bound idx)) (hr : RawTermDenotes nodes e r) : r = .bound idx.val := by
  cases hr with
  | bound hc' => rw [hc] at hc'; cases hc'; rfl
  | _ => rw [hc] at *; simp_all only [Option.some.injEq, reduceCtorEq]

theorem rawTermDenotes_app_inv {nodes : Nat → Option expr_ast.Node} {e f a : U32} {r : RawTerm}
    (hc : nodes e.val = some (.App f a)) (hr : RawTermDenotes nodes e r) :
    ∃ rf ra, r = .app rf ra ∧ RawTermDenotes nodes f rf ∧ RawTermDenotes nodes a ra := by
  cases hr with
  | app hc' hrf hra => rw [hc] at hc'; cases hc'; exact ⟨_, _, rfl, hrf, hra⟩
  | _ => rw [hc] at *; simp_all only [Option.some.injEq, reduceCtorEq]

theorem rawTermDenotes_lam_inv {nodes : Nat → Option expr_ast.Node} {e t b : U32} {r : RawTerm}
    (hc : nodes e.val = some (.Lam t b)) (hr : RawTermDenotes nodes e r) :
    ∃ rt rb, r = .lam rt rb ∧ RawTermDenotes nodes t rt ∧ RawTermDenotes nodes b rb := by
  cases hr with
  | lam hc' hrt hrb => rw [hc] at hc'; cases hc'; exact ⟨_, _, rfl, hrt, hrb⟩
  | _ => rw [hc] at *; simp_all only [Option.some.injEq, reduceCtorEq]

/-- A raw Π node's reading decomposes into its domain's and body's readings. -/
theorem rawTermDenotes_pi_inv {nodes : Nat → Option expr_ast.Node} {e a b : U32} {r : RawTerm}
    (hr : RawTermDenotes nodes e r) (hc : nodes e.val = some (.Pi a b)) :
    ∃ ra rb, r = .pi ra rb ∧ RawTermDenotes nodes a ra ∧ RawTermDenotes nodes b rb := by
  cases hr with
  | pi hc' ha hb => rw [hc] at hc'; cases hc'; exact ⟨_, _, rfl, ha, hb⟩
  | _ => rename_i hc'; rw [hc] at hc'; cases hc'

theorem rawTermDenotes_letE_inv {nodes : Nat → Option expr_ast.Node} {e t v b : U32} {r : RawTerm}
    (hc : nodes e.val = some (.Let t v b)) (hr : RawTermDenotes nodes e r) :
    ∃ rt rv rb, r = .letE rt rv rb ∧
      RawTermDenotes nodes t rt ∧ RawTermDenotes nodes v rv ∧ RawTermDenotes nodes b rb := by
  cases hr with
  | letE hc' hrt hrv hrb => rw [hc] at hc'; cases hc'; exact ⟨_, _, _, rfl, hrt, hrv, hrb⟩
  | _ => rw [hc] at *; simp_all only [Option.some.injEq, reduceCtorEq]

private theorem rawTermDenotes_proj_inv {nodes : Nat → Option expr_ast.Node} {e owner idx s : U32} {r : RawTerm}
    (hc : nodes e.val = some (.Proj owner idx s)) (hr : RawTermDenotes nodes e r) :
    ∃ rs, r = .proj owner idx rs ∧ RawTermDenotes nodes s rs := by
  cases hr with
  | proj hc' hrs => rw [hc] at hc'; cases hc'; exact ⟨_, rfl, hrs⟩
  | _ => rw [hc] at *; simp_all only [Option.some.injEq, reduceCtorEq]

theorem exprProjTeleOK_app_inv {ζ : Sigs} {E : Env ζ} {pre : punitEnv.as ⟶ E.as}
    {B : BindingTable E pre} {nodes : Nat → Option expr_ast.Node} {ℓ n : Nat}
    {e f a : U32} {f' a' : Expr ζ ℓ n}
    (hc : nodes e.val = some (.App f a)) (hpt : ExprProjTeleOK E B nodes e (.app f' a')) :
    ExprProjTeleOK E B nodes f f' ∧ ExprProjTeleOK E B nodes a a' := by
  cases hpt with
  | app hcp hpf hpa => rw [hc] at hcp; cases hcp; exact ⟨hpf, hpa⟩
  | _ => rw [hc] at *; simp_all only [Option.some.injEq, reduceCtorEq]

theorem exprProjTeleOK_lam_inv {ζ : Sigs} {E : Env ζ} {pre : punitEnv.as ⟶ E.as}
    {B : BindingTable E pre} {nodes : Nat → Option expr_ast.Node} {ℓ n : Nat}
    {e t b : U32} {t' : Expr ζ ℓ n} {b' : Expr ζ ℓ (n + 1)}
    (hc : nodes e.val = some (.Lam t b)) (hpt : ExprProjTeleOK E B nodes e (.lam t' b')) :
    ExprProjTeleOK E B nodes t t' ∧ ExprProjTeleOK E B nodes b b' := by
  cases hpt with
  | lam hcp hpt' hpb => rw [hc] at hcp; cases hcp; exact ⟨hpt', hpb⟩
  | _ => rw [hc] at *; simp_all only [Option.some.injEq, reduceCtorEq]

theorem exprProjTeleOK_pi_inv {ζ : Sigs} {E : Env ζ} {pre : punitEnv.as ⟶ E.as}
    {B : BindingTable E pre} {nodes : Nat → Option expr_ast.Node} {ℓ n : Nat}
    {e t b : U32} {t' : Expr ζ ℓ n} {b' : Expr ζ ℓ (n + 1)}
    (hc : nodes e.val = some (.Pi t b)) (hpt : ExprProjTeleOK E B nodes e (.forallE t' b')) :
    ExprProjTeleOK E B nodes t t' ∧ ExprProjTeleOK E B nodes b b' := by
  cases hpt with
  | pi hcp hpt' hpb => rw [hc] at hcp; cases hcp; exact ⟨hpt', hpb⟩
  | _ => rw [hc] at *; simp_all only [Option.some.injEq, reduceCtorEq]

theorem exprProjTeleOK_letE_inv {ζ : Sigs} {E : Env ζ} {pre : punitEnv.as ⟶ E.as}
    {B : BindingTable E pre} {nodes : Nat → Option expr_ast.Node} {ℓ n : Nat}
    {e t v b : U32} {t' v' : Expr ζ ℓ n} {b' : Expr ζ ℓ (n + 1)}
    (hc : nodes e.val = some (.Let t v b)) (hpt : ExprProjTeleOK E B nodes e (.letE t' v' b')) :
    ExprProjTeleOK E B nodes t t' ∧ ExprProjTeleOK E B nodes v v' ∧ ExprProjTeleOK E B nodes b b' := by
  cases hpt with
  | letE hcp hpt' hpv hpb => rw [hc] at hcp; cases hcp; exact ⟨hpt', hpv, hpb⟩
  | _ => rw [hc] at *; simp_all only [Option.some.injEq, reduceCtorEq]

private theorem renameCtx_commExpr {ζ : Sigs} {ℓ n₁ m₁ n₂ m₂ : Nat}
    {Ξ₁ : Leap.EndStatement.LocalContext ζ ℓ n₁ m₁} {Ξ₂ : Leap.EndStatement.LocalContext ζ ℓ n₂ m₂}
    {ρ : Ren n₁ n₂} {σ_ctx : Subst ζ ℓ m₁ m₂}
    (hComm : ∀ v : Var n₁, (Expr.var (ρ v)).subst Ξ₂.letSubst = (Ξ₁.letSubst v).subst σ_ctx)
    (x : Expr ζ ℓ n₁) :
    (x.rename ρ).subst Ξ₂.letSubst = (x.subst Ξ₁.letSubst).subst σ_ctx := by
  rw [Expr.rename_subst, Expr.subst_subst]
  exact congrArg (fun s => x.subst s) (funext fun v => by simpa [Subst.precomp, Subst.comp] using hComm v)

private theorem renameCtx_commLift {ζ : Sigs} {ℓ n₁ m₁ n₂ m₂ : Nat}
    {Ξ₁ : Leap.EndStatement.LocalContext ζ ℓ n₁ m₁} {Ξ₂ : Leap.EndStatement.LocalContext ζ ℓ n₂ m₂}
    {ρ : Ren n₁ n₂} {σ_ctx : Subst ζ ℓ m₁ m₂} {t' : Expr ζ ℓ n₁}
    (hComm : ∀ v : Var n₁, (Expr.var (ρ v)).subst Ξ₂.letSubst = (Ξ₁.letSubst v).subst σ_ctx)
    (v : Var (n₁ + 1)) :
    (Expr.var (ρ.lift v)).subst (Ξ₂.snocVar (t'.rename ρ)).letSubst =
    ((Ξ₁.snocVar t').letSubst v).subst σ_ctx.lift := by
  cases v using Fin.lastCases with
  | last => simp [Ren.lift, LocalContext.letSubst, Subst.lift]
  | cast j =>
    rw [Ren.lift_castSucc, Expr.subst_var]
    simp only [LocalContext.letSubst, Subst.lift_castSucc, Expr.wk_subst_lift]
    exact congrArg Expr.wk (hComm j)

private theorem renameCtx_boundLift {n₁ n₂ d : Nat} {ρ : Ren n₁ n₂}
    (hd₁ : d ≤ n₁) (hd₂ : d ≤ n₂)
    (hρb : ∀ i (hi : i < d), ρ ⟨n₁ - 1 - i, by omega⟩ = ⟨n₂ - 1 - i, by omega⟩)
    (i : Nat) (hi : i < d + 1) :
    ρ.lift ⟨n₁ + 1 - 1 - i, by omega⟩ = ⟨n₂ + 1 - 1 - i, by omega⟩ := by
  cases i with
  | zero => simp [Ren.lift, Fin.last]
  | succ j =>
    have h1 : (⟨n₁ + 1 - 1 - (j + 1), by omega⟩ : Var (n₁ + 1)) =
        Fin.castSucc ⟨n₁ - 1 - j, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [h1, Ren.lift_castSucc, hρb j (by omega)]
    exact Fin.ext (by dsimp; omega)

private theorem renameCtx_freeLift {n₁ n₂ : Nat} {φ₁ : U32 → Option (Var n₁)}
    {φ₂ : U32 → Option (Var n₂)} {ρ : Ren n₁ n₂}
    (hφ : ∀ fv v, φ₁ fv = some v → φ₂ fv = some (ρ v))
    (fv : U32) (v : Var (n₁ + 1)) (hv : liftFree φ₁ fv = some v) :
    liftFree φ₂ fv = some (ρ.lift v) := by
  simp only [liftFree, Option.map_eq_some_iff] at hv ⊢
  obtain ⟨v₀, hv₀, rfl⟩ := hv
  exact ⟨ρ v₀, hφ fv v₀ hv₀, (Ren.lift_castSucc ρ v₀).symm⟩

private theorem renameCtx_commLet {ζ : Sigs} {ℓ n₁ m₁ n₂ m₂ : Nat}
    {Ξ₁ : Leap.EndStatement.LocalContext ζ ℓ n₁ m₁} {Ξ₂ : Leap.EndStatement.LocalContext ζ ℓ n₂ m₂}
    {ρ : Ren n₁ n₂} {σ_ctx : Subst ζ ℓ m₁ m₂} {t' v' : Expr ζ ℓ n₁}
    (hComm : ∀ v : Var n₁, (Expr.var (ρ v)).subst Ξ₂.letSubst = (Ξ₁.letSubst v).subst σ_ctx)
    (x : Var (n₁ + 1)) :
    (Expr.var (ρ.lift x)).subst (Ξ₂.snocLet (t'.rename ρ) (v'.rename ρ)).letSubst =
    ((Ξ₁.snocLet t' v').letSubst x).subst σ_ctx := by
  cases x using Fin.lastCases with
  | last =>
    rw [Ren.lift_last, Expr.subst_var]
    simp only [LocalContext.letSubst, Subst.extend_last]
    exact renameCtx_commExpr hComm v'
  | cast j =>
    rw [Ren.lift_castSucc, Expr.subst_var]
    simp only [LocalContext.letSubst, Subst.extend_castSucc]
    exact hComm j

private theorem renameCtx_subLetEq {ζ : Sigs} {ℓ n₁ m₁ : Nat}
    {Ξ₁ : Leap.EndStatement.LocalContext ζ ℓ n₁ m₁} {t' v' : Expr ζ ℓ n₁} (b' : Expr ζ ℓ (n₁ + 1)) :
    (b'.subst Ξ₁.letSubst.lift).inst (v'.subst Ξ₁.letSubst) =
    b'.subst (Ξ₁.snocLet t' v').letSubst := by
  rw [Expr.inst, Expr.subst_subst]
  refine congrArg (fun s => b'.subst s) (funext fun x => ?_)
  cases x using Fin.lastCases with
  | last => simp [Subst.comp, Subst.lift, LocalContext.letSubst, Subst.extend_last]
  | cast j =>
    simp [Subst.comp, Subst.lift_castSucc, LocalContext.letSubst, Subst.extend_castSucc,
      Expr.wk, Expr.wkFrom_subst, Expr.subst_id]

private theorem renameCtx_proj_type {ζ : Sigs} {E : Env ζ} {ℓ n₁ m₁ n₂ m₂ : Nat}
    {Ξ₁ : Leap.EndStatement.LocalContext ζ ℓ n₁ m₁} {Ξ₂ : Leap.EndStatement.LocalContext ζ ℓ n₂ m₂}
    {ρ : Ren n₁ n₂} {σ_ctx : Subst ζ ℓ m₁ m₂}
    {ι : IndSig} {η : Head ζ (.inductive ι)} {sSort : Fin ι.nsorts}
    {hi : IsEmpty (Fin (ι.nindices sSort))} {ls : Fin ι.nlevels → Level ℓ}
    {ps_raw : Fin ι.nparams → Expr ζ ℓ n₁} {s' : Expr ζ ℓ n₁}
    (hComm : ∀ v : Var n₁, (Expr.var (ρ v)).subst Ξ₂.letSubst = (Ξ₁.letSubst v).subst σ_ctx)
    (hσWF : E[Ξ₂.toCtx] ⊢ σ_ctx ⊣ Ξ₁.toCtx)
    (hsty : E[Ξ₁.toCtx] ⊢ s'.subst Ξ₁.letSubst :
      .ind η sSort ls (fun p => (ps_raw p).subst Ξ₁.letSubst) hi.elim) :
    E[Ξ₂.toCtx] ⊢ (s'.rename ρ).subst Ξ₂.letSubst :
      .ind η sSort ls (fun p => ((ps_raw p).rename ρ).subst Ξ₂.letSubst) hi.elim := by
  rw [renameCtx_commExpr hComm s']
  have hsub := hsty.substitution hσWF
  rw [Expr.subst_ind] at hsub
  have hps : (fun p => ((ps_raw p).subst Ξ₁.letSubst).subst σ_ctx) =
      (fun p => ((ps_raw p).rename ρ).subst Ξ₂.letSubst) :=
    funext fun p => (renameCtx_commExpr hComm (ps_raw p)).symm
  have his : (fun i => (hi.elim i : Expr ζ ℓ m₁).subst σ_ctx) = (fun i => hi.elim i) :=
    funext fun i => (hi.false i).elim
  rw [hps, his] at hsub
  exact hsub

private theorem renameCtx_canonicalProj {ζ : Sigs} {E : Env ζ} {pre : punitEnv.as ⟶ E.as}
    {ι : IndSig} {η : Head ζ (.inductive ι)} {ℓ n₁ n₂ : Nat}
    {sSort : Fin ι.nsorts} {c : Fin (ι.nctors sSort)} {hi : IsEmpty (Fin (ι.nindices sSort))}
    {ls : Fin ι.nlevels → Level ℓ} {v : Level ℓ} {ps_raw : Fin ι.nparams → Expr ζ ℓ n₁}
    {fieldIdx : Fin (ι.ctors sSort c).nfields ⊕ Fin (ι.ctors sSort c).nrecFields}
    {s' : Expr ζ ℓ n₁} (ρ : Ren n₁ n₂) :
    (canonicalProjTerm E η (Head.here.map pre.sigs) sSort c hi ls v ps_raw fieldIdx s').rename ρ =
      canonicalProjTerm E η (Head.here.map pre.sigs) sSort c hi ls v (fun p => (ps_raw p).rename ρ)
        fieldIdx (s'.rename ρ) := by
  have hRenEqSub : ∀ (x : Expr ζ ℓ n₁), x.rename ρ = x.subst (fun u => .var (ρ u)) := fun x => by
    have h1 : x.rename ρ = (x.rename ρ).subst Subst.id := (Expr.subst_id _).symm
    rw [h1, Expr.rename_subst]; rfl
  rw [hRenEqSub, Metalean.Checker.Value.canonicalProjTerm_subst, ← hRenEqSub s']
  congr 1; funext p; exact (hRenEqSub (ps_raw p)).symm

/-- General one-step or multi-step weakening of `ExprDenotes` + `ExprProjTeleOK` for terms with
no loose bound variables (`r.maxBound = 0`), transported along any `SubstWF` witnessing `letSubst`
commutation with `Ren.wkN` / `wk`. -/
theorem exprDenotes_rename_ctx {ζ : Sigs} {E : Env ζ}
    {pre : punitEnv.as ⟶ E.as} {B : BindingTable E pre}
    {nodes : Nat → Option expr_ast.Node} {levels : Nat → Option level_ast.Univ}
    {ps : List U32} {hnodup : ps.Nodup} :
    ∀ {n₁ m₁ : Nat} {Ξ₁ : Leap.EndStatement.LocalContext ζ ps.length n₁ m₁} {φ₁ : U32 → Option (Var n₁)}
      {e : U32} {e' : Expr ζ ps.length n₁},
      ExprDenotes E .all B nodes levels ps hnodup Ξ₁ φ₁ e e' →
      ExprProjTeleOK E B nodes e e' →
      ∀ {n₂ m₂ : Nat} (Ξ₂ : Leap.EndStatement.LocalContext ζ ps.length n₂ m₂) (φ₂ : U32 → Option (Var n₂))
        (ρ : Ren n₁ n₂) (σ_ctx : Subst ζ ps.length m₁ m₂) (d : Nat) (r : RawTerm),
        RawTermDenotes nodes e r →
        r.maxBound ≤ d →
        ∀ (hd₁ : d ≤ n₁) (hd₂ : d ≤ n₂),
        (∀ i (hi : i < d), ρ ⟨n₁ - 1 - i, by omega⟩ = ⟨n₂ - 1 - i, by omega⟩) →
        (∀ fv v, φ₁ fv = some v → φ₂ fv = some (ρ v)) →
        (∀ v : Var n₁, (Expr.var (ρ v)).subst Ξ₂.letSubst = (Ξ₁.letSubst v).subst σ_ctx) →
        (E[Ξ₂.toCtx] ⊢ σ_ctx ⊣ Ξ₁.toCtx) →
        (E[Ξ₁.toCtx] ⊢ ok) →
        (∃ T, E[Ξ₁.toCtx] ⊢ e'.subst Ξ₁.letSubst : T) →
        ExprDenotes E .all B nodes levels ps hnodup Ξ₂ φ₂ e (e'.rename ρ) ∧
        ExprProjTeleOK E B nodes e (e'.rename ρ) := by
  intro n₁ m₁ Ξ₁ φ₁ e e' hden
  induction hden with
  | @bound n₁ m₁ Ξ₁ φ₁ e idx hlt hc =>
    intro _ n₂ m₂ Ξ₂ φ₂ ρ _ d r hr hmb hd₁ hd₂ hρb _ _ _ _ _
    obtain rfl := rawTermDenotes_bound_inv hc hr
    simp only [RawTerm.maxBound] at hmb
    have hidxD : idx.val < d := by omega
    have hren : (@Expr.var ζ ps.length n₁ ⟨n₁ - 1 - idx.val, by omega⟩).rename ρ =
        .var ⟨n₂ - 1 - idx.val, by omega⟩ := by
      rw [← Expr.subst_vars, Expr.subst_var]
      exact congrArg Expr.var (hρb idx.val hidxD)
    rw [hren]
    exact ⟨.bound (by omega) hc, .bound hc⟩
  | @free n₁ m₁ Ξ₁ φ₁ e fv v hc hfv =>
    intro _ n₂ m₂ Ξ₂ φ₂ ρ _ _ _ _ _ _ _ _ hφ _ _ _ _
    exact ⟨.free hc (hφ fv v hfv), .free hc⟩
  | @sort n₁ m₁ Ξ₁ φ₁ e l u hc hu =>
    intro _ n₂ m₂ Ξ₂ φ₂ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    exact ⟨.sort hc hu, .sort hc⟩
  | @const n₁ m₁ Ξ₁ φ₁ e cname us ls occ rc t hc hres hco hls hdt =>
    intro _ n₂ m₂ Ξ₂ φ₂ ρ _ _ _ _ _ _ _ _ _ _ _ _ _
    rw [Expr.wkClosed_rename]
    exact ⟨.const hc hres hco hls hdt, .const hc⟩
  | @natLit n₁ m₁ Ξ₁ φ₁ e k t hc hlit =>
    intro _ n₂ m₂ Ξ₂ φ₂ ρ _ _ _ _ _ _ _ _ _ _ _ _ _
    rw [Expr.wkClosed_rename]
    exact ⟨.natLit hc hlit, .natLit hc⟩
  | @strLit n₁ m₁ Ξ₁ φ₁ e s t hc hlit =>
    intro _ n₂ m₂ Ξ₂ φ₂ ρ _ _ _ _ _ _ _ _ _ _ _ _ _
    rw [Expr.wkClosed_rename]
    exact ⟨.strLit hc hlit, .strLit hc⟩
  | @app n₁ m₁ Ξ₁ φ₁ e f a f' a' hc _ _ ihf iha =>
    intro hpt n₂ m₂ Ξ₂ φ₂ ρ σ_ctx d r hr hmb hd₁ hd₂ hρb hφ hComm hσWF hok₁ ⟨_, hTy⟩
    obtain ⟨rf, ra, rfl, hrf, hra⟩ := rawTermDenotes_app_inv hc hr
    obtain ⟨hpf, hpa⟩ := exprProjTeleOK_app_inv hc hpt
    simp only [RawTerm.maxBound, Nat.max_le] at hmb
    rw [Expr.subst_app] at hTy
    obtain ⟨_, _, hfTy, haTy, _⟩ := Defeq.app_inv hTy
    obtain ⟨df, pf⟩ := ihf hpf Ξ₂ φ₂ ρ σ_ctx d rf hrf hmb.1 hd₁ hd₂ hρb hφ hComm hσWF hok₁ ⟨_, hfTy⟩
    obtain ⟨da, pa⟩ := iha hpa Ξ₂ φ₂ ρ σ_ctx d ra hra hmb.2 hd₁ hd₂ hρb hφ hComm hσWF hok₁ ⟨_, haTy⟩
    exact ⟨.app hc df da, .app hc pf pa⟩
  | @lam n₁ m₁ Ξ₁ φ₁ e t b t' b' hc _ _ iht ihb =>
    intro hpt n₂ m₂ Ξ₂ φ₂ ρ σ_ctx d r hr hmb hd₁ hd₂ hρb hφ hComm hσWF hok₁ ⟨_, hTy⟩
    obtain ⟨rt, rb, rfl, hrt, hrb⟩ := rawTermDenotes_lam_inv hc hr
    obtain ⟨hpt', hpb⟩ := exprProjTeleOK_lam_inv hc hpt
    simp only [RawTerm.maxBound, Nat.max_le] at hmb
    rw [Expr.subst_lam] at hTy
    obtain ⟨B₀, hbTy, hPiEq⟩ := Defeq.lam_inv hTy hok₁
    obtain ⟨_, hPiSort⟩ := hPiEq.right
    obtain ⟨⟨uT, hTSort⟩, _⟩ := Defeq.forallE_inv hPiSort
    obtain ⟨dt, pt⟩ := iht hpt' Ξ₂ φ₂ ρ σ_ctx d rt hrt hmb.1 hd₁ hd₂ hρb hφ hComm hσWF hok₁ ⟨_, hTSort⟩
    have hσLift : E[(Ξ₂.snocVar (t'.rename ρ)).toCtx] ⊢ σ_ctx.lift ⊣ (Ξ₁.snocVar t').toCtx := by
      simp only [LocalContext.toCtx, renameCtx_commExpr hComm t']
      exact SubstWF.lift ⟨uT, hTSort⟩ hσWF
    obtain ⟨db, pb⟩ := ihb hpb (Ξ₂.snocVar (t'.rename ρ)) (liftFree φ₂) ρ.lift σ_ctx.lift
      (d + 1) rb hrb (by omega) (by omega) (by omega) (renameCtx_boundLift hd₁ hd₂ hρb)
      (renameCtx_freeLift hφ) (renameCtx_commLift hComm) hσLift (hok₁.snoc ⟨uT, hTSort⟩) ⟨B₀, hbTy⟩
    exact ⟨.lam hc dt db, .lam hc pt pb⟩
  | @pi n₁ m₁ Ξ₁ φ₁ e t b t' b' hc _ _ iht ihb =>
    intro hpt n₂ m₂ Ξ₂ φ₂ ρ σ_ctx d r hr hmb hd₁ hd₂ hρb hφ hComm hσWF hok₁ ⟨_, hTy⟩
    obtain ⟨rt, rb, rfl, hrt, hrb⟩ := rawTermDenotes_pi_inv hr hc
    obtain ⟨hpt', hpb⟩ := exprProjTeleOK_pi_inv hc hpt
    simp only [RawTerm.maxBound, Nat.max_le] at hmb
    rw [Expr.subst_forallE] at hTy
    obtain ⟨⟨uT, hTSort⟩, ⟨_, hBSort⟩⟩ := Defeq.forallE_inv hTy
    obtain ⟨dt, pt⟩ := iht hpt' Ξ₂ φ₂ ρ σ_ctx d rt hrt hmb.1 hd₁ hd₂ hρb hφ hComm hσWF hok₁ ⟨_, hTSort⟩
    have hσLift : E[(Ξ₂.snocVar (t'.rename ρ)).toCtx] ⊢ σ_ctx.lift ⊣ (Ξ₁.snocVar t').toCtx := by
      simp only [LocalContext.toCtx, renameCtx_commExpr hComm t']
      exact SubstWF.lift ⟨uT, hTSort⟩ hσWF
    obtain ⟨db, pb⟩ := ihb hpb (Ξ₂.snocVar (t'.rename ρ)) (liftFree φ₂) ρ.lift σ_ctx.lift
      (d + 1) rb hrb (by omega) (by omega) (by omega) (renameCtx_boundLift hd₁ hd₂ hρb)
      (renameCtx_freeLift hφ) (renameCtx_commLift hComm) hσLift (hok₁.snoc ⟨uT, hTSort⟩) ⟨_, hBSort⟩
    exact ⟨.pi hc dt db, .pi hc pt pb⟩
  | @letE n₁ m₁ Ξ₁ φ₁ e t v b t' v' b' hc _ _ _ iht ihv ihb =>
    intro hpt n₂ m₂ Ξ₂ φ₂ ρ σ_ctx d r hr hmb hd₁ hd₂ hρb hφ hComm hσWF hok₁ ⟨_, hTy⟩
    obtain ⟨rt, rv, rb, rfl, hrt, hrv, hrb⟩ := rawTermDenotes_letE_inv hc hr
    obtain ⟨hpt', hpv, hpb⟩ := exprProjTeleOK_letE_inv hc hpt
    simp only [RawTerm.maxBound, Nat.max_le] at hmb
    rw [Expr.subst_letE] at hTy
    obtain ⟨r0, ⟨_, hTSort⟩, hvTy, hbInst, _⟩ := Defeq.letE_inv hTy hok₁
    obtain ⟨dt, pt⟩ := iht hpt' Ξ₂ φ₂ ρ σ_ctx d rt hrt hmb.1 hd₁ hd₂ hρb hφ hComm hσWF hok₁ ⟨_, hTSort⟩
    obtain ⟨dv, pv⟩ := ihv hpv Ξ₂ φ₂ ρ σ_ctx d rv hrv hmb.2.1 hd₁ hd₂ hρb hφ hComm hσWF hok₁ ⟨_, hvTy⟩
    have hbLetTy : E[(Ξ₁.snocLet t' v').toCtx] ⊢ b'.subst (Ξ₁.snocLet t' v').letSubst : r0 := by
      rw [← renameCtx_subLetEq b']; exact hbInst
    obtain ⟨db, pb⟩ := ihb hpb (Ξ₂.snocLet (t'.rename ρ) (v'.rename ρ)) (liftFree φ₂) ρ.lift σ_ctx
      (d + 1) rb hrb (by omega) (by omega) (by omega) (renameCtx_boundLift hd₁ hd₂ hρb)
      (renameCtx_freeLift hφ) (renameCtx_commLet hComm) hσWF hok₁ ⟨r0, hbLetTy⟩
    exact ⟨.letE hc dt dv db, .letE hc pt pv pb⟩
  | @proj ι η n₁ m₁ Ξ₁ φ₁ e owner idx s s' occ sSort c hi ls v ps_raw fieldIdx dec
      hc hres hco hdec huniq hlt hfi _ hsty hok hgp ihs =>
    intro hpt n₂ m₂ Ξ₂ φ₂ ρ σ_ctx d r hr hmb hd₁ hd₂ hρb hφ hComm hσWF hok₁ ⟨_, _⟩
    obtain ⟨rs, rfl, hrs⟩ := rawTermDenotes_proj_inv hc hr
    obtain ⟨hps, hptok⟩ := exprProjTeleOK_proj_inv hc hres hco hdec hpt
    simp only [RawTerm.maxBound] at hmb
    obtain ⟨ds, ps'⟩ := ihs hps Ξ₂ φ₂ ρ σ_ctx d rs hrs hmb hd₁ hd₂ hρb hφ hComm hσWF hok₁ ⟨_, hsty⟩
    have hsty2 := renameCtx_proj_type hComm hσWF hsty
    rw [renameCtx_canonicalProj ρ]
    exact ⟨.proj hc hres hco hdec huniq hlt hfi ds hsty2 hok hgp,
      .proj hc hres hco hdec huniq hlt hfi ps' hptok⟩

end Layered.Check
