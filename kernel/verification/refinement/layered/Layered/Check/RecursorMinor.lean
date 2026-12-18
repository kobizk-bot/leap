import Layered.Check.RecursorCanon

/-!
# A Recursor's Minor Premises Against the Public Ones

Each minor premise binds its constructor's fields, the induction hypotheses of its recursive fields, and returns the
motive at the constructor's target indices applied to the constructor. Read over the parameters and motives, it is
convertible to the public minor premise type `publicCaseType`.

Coverage restriction: a recursive field has an empty argument telescope (its type is the family applied to the
parameters and indices); `Acc`-like and infinitary families such as `Nat → T` fields are not covered.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Metalean CategoryTheory
open Metalean.Checker.Value
open Leap.EndStatement
  (Occurrence RoleCoord IndBlockDecor BindingTable LocalContext ExprDenotes liftFree
    denoteCoord litC litN litL litS fixedSpellings arenaCell UnivDenotes listToFinFun
    publicRecrTele publicPrimaryCaseBinders publicAuxCaseBinders recrHeadSpecWithPerm publicCaseType
    publicCaseTele)
open Leap.Refinement.Fixpoint Leap.Refinement.Terms Leap.Refinement.Levels
open Layered.Terms Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound

namespace Layered.Check






theorem rename_exprRecast_pi {ζ : Sigs} {ℓ np n M N a : Nat} (hn : np = n) (hM : M = N) (h : n ≤ N)
    (hb' : M + a = N + a) (SF : Metalean.Ctx ζ ℓ np (np + a)) (Ret : Expr ζ ℓ (np + a)) :
    (exprRecast rfl hn (SF.pi Ret)).rename (midRen h 0) =
      (teleRecast hM hb' (Metalean.Ctx.substN (fun v : Var np => (Expr.var ⟨v.val, by omega⟩ : Expr ζ ℓ M)) a SF)).pi
        (exprRecast rfl hb' (Ret.subst (Subst.liftN (fun v : Var np => (Expr.var ⟨v.val, by omega⟩ : Expr ζ ℓ M)) a))) := by
  subst hn hM
  change (SF.pi Ret).rename (midRen h 0) = (Metalean.Ctx.substN _ a SF).pi (Ret.subst _)
  rw [← subst_emb_eq_rename h, Metalean.Ctx.pi_subst]



/-- Convertible family types of the same family have convertible indices. -/
theorem typeEq_ind_inj {ζ : Sigs} {E : Env ζ} (hE : EnvWF E) {ℓ n : Nat} {Γ : Metalean.Ctx ζ ℓ 0 n}
    (hΓ : E[Γ] ⊢ ok) {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts} {ls ls' : Fin ι.nlevels → Level ℓ}
    {ps₁ ps₂ : Fin ι.nparams → Expr ζ ℓ n} {is₁ is₂ : Fin (ι.nindices s) → Expr ζ ℓ n}
    (h : E[Γ] ⊢ .ind η s ls ps₁ is₁ ≡ .ind η s ls' ps₂ is₂ typ) :
    ls = ls' ∧ ∀ i, ∃ t : Expr ζ ℓ n, E[Γ] ⊢ is₁ i ≡ is₂ i : t := by
  obtain ⟨l, hd⟩ := h.sort_uniq hE hΓ
  obtain ⟨_, _, -, -, hsort⟩ := DefeqR.ind_inv hd.left
  have hd' := Defeq.retype hE hΓ hd (hsort.conv hd.left)
  obtain ⟨hls, -, his⟩ := Defeq.ind_inj hE hΓ hd'
  exact ⟨hls, his⟩


end Layered.Check
