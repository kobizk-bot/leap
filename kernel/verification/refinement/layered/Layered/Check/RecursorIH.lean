import Layered.Check.RecursorMinor

/-!
# A Recursor's Induction Hypotheses

The positivity check records each recursive field's shape: a Π over the constructor's earlier locals and the field's
own argument locals, ending in the application of a block family. A minor premise reopens the shape at its own
parameter and field locals, opens fresh argument locals, and binds the induction hypothesis over them: the motive at
the family's indices applied to the field at the arguments. When the shape's closed reading is convertible to the Π of
the constructor's parameters and earlier fields over the field's telescope and family, the arguments read as that
telescope and the family as that family, for any length of the telescope.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Metalean CategoryTheory
open Metalean.Checker.Value
open Leap.EndStatement
  (Occurrence RoleCoord IndBlockDecor BindingTable LocalContext ExprDenotes liftFree arenaCell UnivDenotes denoteCoord
    listToFinFun)
open Leap.Refinement.Fixpoint Leap.Refinement.Terms Leap.Refinement.Levels
open Layered.Terms Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound
open Leap.SessionTheory (CtxEquiv ctxEquiv_get_eq typeEq_ctxEquiv_toRight)

namespace Layered.Check



/-- Stacked locals over `S` read as locals stacked over a base that stacks `S`. -/
theorem extendFreeStack_unstack_cast {k : Nat} (φ₀ : U32 → Option (Var k)) (S clos : List U32)
    (h : k + (clos ++ S).length = k + S.length + clos.length) :
    (fun fv => (extendFreeStack φ₀ (clos ++ S) fv).map (Fin.cast h)) = extendFreeStack (extendFreeStack φ₀ S) clos := by
  funext fv
  rw [← extendFreeStack_append_cast φ₀ S clos h.symm fv, Option.map_map]
  cases extendFreeStack (extendFreeStack φ₀ S) clos fv <;> rfl

/-- **Unstacking a binder list.** A binder list read with the locals `clos ++ S` stacked reads with only `clos`
stacked over a base map that stacks `S`: the inverse of `BindRawDenotes.rebase`. -/
theorem BindRawDenotes.unstack {L : LogicalWorld} {k : Nat} {φ₀ : U32 → Option (Var k)} (S : List U32) :
    ∀ (qs : List (U32 × RawTerm)) (clos clos' C' : List U32)
      (Γ : Metalean.Ctx L.ζ L.ps.length 0 (k + (clos ++ S).length))
      (Δ : Metalean.Ctx L.ζ L.ps.length (k + (clos ++ S).length) (k + C'.length)) {m' : Nat}
      (Ξ' : Leap.EndStatement.LocalContext L.ζ L.ps.length (k + C'.length) m')
      (h₁ : k + (clos ++ S).length = k + S.length + clos.length)
      (h₂ : k + C'.length = k + S.length + clos'.length),
      C' = clos' ++ S →
      BindRawDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup φ₀ (clos ++ S) (varTele Γ) qs C' Δ Ξ' →
      (∀ q ∈ qs, q.1 ∉ S) →
      ∃ Δ' : Metalean.Ctx L.ζ L.ps.length (k + S.length + clos.length) (k + S.length + clos'.length),
        BindRawDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (extendFreeStack φ₀ S) clos
          (varTele (ctxRecast rfl h₁ Γ)) qs clos' Δ' (varTele (ctxRecast rfl h₂ (Γ ++ Δ))) ∧
        ctxRecast rfl h₂ (Γ ++ Δ) = ctxRecast rfl h₁ Γ ++ Δ'
  | [], clos, clos', C', Γ, Δ, _, Ξ', h₁, h₂, hC, h, _ => by
    cases h
    obtain rfl := List.append_cancel_right hC
    exact ⟨.nil, .nil, rfl⟩
  | (xi, rT) :: rest, clos, clos', C', Γ, Δ, _, Ξ', h₁, h₂, hC, h, hqS => by
    cases h with
    | @cons _ _ _ _ _ _ ty A _ _ Δ_rest _ hxiFresh hxiNot hTyR hTyD hTyP hRest =>
    have hxS : xi ∉ S := hqS _ List.mem_cons_self
    have hxc : xi ∉ clos := fun hm => hxiNot (List.mem_append_left _ hm)
    have hφx : extendFreeStack φ₀ S xi = none := by
      rw [extendFreeStack_not_mem φ₀ S xi hxS, hxiFresh]; rfl
    have hA := exprDenotes_recast h₁ hTyD
    rw [extendFreeStack_unstack_cast φ₀ S clos h₁] at hA
    have h₁' : k + ((xi :: clos) ++ S).length = k + S.length + (xi :: clos).length := by
      simp; omega
    obtain ⟨Δ'r, hbR, heqR⟩ := BindRawDenotes.unstack S rest (xi :: clos) clos' C' (Γ.snoc A) Δ_rest Ξ' h₁' h₂ hC
      hRest (fun q hq => hqS q (List.mem_cons_of_mem _ hq))
    have hsn : ctxRecast rfl h₁' (Γ.snoc A) = (ctxRecast rfl h₁ Γ).snoc (exprRecast rfl h₁ A) :=
      ctxRecast_append_snoc h₁ h₁' Γ A
    have hassoc : Γ ++ ((Tele.nil.snoc A) ++ Δ_rest) = (Γ.snoc A) ++ Δ_rest := by
      rw [← Tele.append_assoc]; rfl
    refine ⟨Tele.append (Tele.nil.snoc (exprRecast rfl h₁ A)) Δ'r, ?_, ?_⟩
    · rw [hassoc]
      have hb : BindRawDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (extendFreeStack φ₀ S) (xi :: clos)
          (varTele (ctxRecast rfl h₁' (Γ.snoc A))) rest clos' Δ'r
          (varTele (ctxRecast rfl h₂ (Γ.snoc A ++ Δ_rest))) := hbR
      rw [hsn] at hb
      exact .cons hφx hxc hTyR hA (exprProjTeleOK_recast h₁ hTyP) hb
    · rw [hassoc]
      have he : ctxRecast rfl h₂ (Γ.snoc A ++ Δ_rest) = Tele.append (ctxRecast rfl h₁' (Γ.snoc A)) Δ'r := heqR
      rw [he, hsn]
      exact Tele.append_assoc (ctxRecast rfl h₁ Γ) (Tele.nil.snoc (exprRecast rfl h₁ A)) Δ'r


/-- **Renaming a reading's base.** A reading over `Γ₁ ++ Δ` of a term without loose bound variables reads over
`Γ₂` extended by `Δ` substituted along a typed renaming `ρ` of the base, as its renaming, under any free map that
sends the locals the reading maps to their renamed variables. -/
theorem exprDenotes_rename_base {L : LogicalWorld} {n₁ n₂ k : Nat} {Γ₁ : Metalean.Ctx L.ζ L.ps.length 0 n₁}
    {Γ₂ : Metalean.Ctx L.ζ L.ps.length 0 n₂} (ρ : Ren n₁ n₂)
    (hρ : L.E[Γ₂] ⊢ (fun v => Expr.var (ρ v) : Subst L.ζ L.ps.length n₁ n₂) ⊣ Γ₁)
    {Δ : Metalean.Ctx L.ζ L.ps.length n₁ (n₁ + k)}
    (hΔ : TeleWF L.E (fun _ => True) Γ₁ Δ) (hΓΔ : L.E[Γ₁ ++ Δ] ⊢ ok)
    {φ : U32 → Option (Var (n₁ + k))} {e : U32} {t : Expr L.ζ L.ps.length (n₁ + k)} {r : RawTerm}
    (hd : ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (varTele (Γ₁ ++ Δ)) φ e t)
    (hp : ExprProjTeleOK L.E L.B L.nodes e t) (hr : RawTermDenotes L.nodes e r) (hmb : r.maxBound = 0)
    (hty : ∃ T, L.E[Γ₁ ++ Δ] ⊢ t : T) {φ₂ : U32 → Option (Var (n₂ + k))}
    (hφ : ∀ fv v, φ fv = some v → φ₂ fv = some (ρ.liftN k v)) :
    ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup
      (varTele (Γ₂ ++ Ctx.substN (fun v => Expr.var (ρ v)) k Δ)) φ₂ e (t.rename (ρ.liftN k)) ∧
    ExprProjTeleOK L.E L.B L.nodes e (t.rename (ρ.liftN k)) := by
  have hσ : L.E[Γ₂ ++ Ctx.substN (fun v => Expr.var (ρ v)) k Δ] ⊢
      (Subst.liftN (fun v => Expr.var (ρ v)) k) ⊣ Γ₁ ++ Δ := SubstWF.liftN hΔ hρ
  refine exprDenotes_rename_ctx hd hp _ _ (ρ.liftN k) (Subst.liftN (fun v => Expr.var (ρ v)) k) 0 r hr (by omega)
    (Nat.zero_le _) (Nat.zero_le _) (fun i hi => absurd hi (Nat.not_lt_zero _)) hφ (fun v => ?_) ?_ ?_ ?_
  · rw [varTele_letSubst, varTele_letSubst, Expr.subst_id, Subst.liftN_vars]
    rfl
  · rw [varTele_toCtx, varTele_toCtx]; exact hσ
  · rw [varTele_toCtx]; exact hΓΔ
  · rw [varTele_toCtx, varTele_letSubst, Expr.subst_id]; exact hty


theorem ren_liftN_val {a n : Nat} (ρ : Ren a n) :
    ∀ (k : Nat) (v : Fin (a + k)),
      (ρ.liftN k v).val = if h : v.val < a then (ρ ⟨v.val, h⟩).val else n + (v.val - a)
  | 0, v => by simp [Ren.liftN]
  | k + 1, v => by
    cases v using Fin.lastCases with
    | last => simp [Ren.liftN, Ren.lift_last]
    | cast v =>
      rw [Ren.liftN, Ren.lift_castSucc, Fin.val_castSucc, ren_liftN_val ρ k v]
      simp

/-- **Renaming a binder list's base.** A binder list read over `Γ₁` extended by `Δpre`, its stacked locals
`clos` read through `φ₁`, reads over `Γ₂` extended by `Δpre` substituted along a typed renaming `ρ`, under any base
map `φ₂` sending `φ₁`'s locals to their renamed variables. -/
theorem bindRaw_rename_base {L : LogicalWorld} {n₁ n₂ : Nat} {Γ₁ : Metalean.Ctx L.ζ L.ps.length 0 n₁}
    {Γ₂ : Metalean.Ctx L.ζ L.ps.length 0 n₂} (ρ : Ren n₁ n₂)
    (hρ : L.E[Γ₂] ⊢ (fun v => Expr.var (ρ v) : Subst L.ζ L.ps.length n₁ n₂) ⊣ Γ₁)
    {φ₁ : U32 → Option (Var n₁)} {φ₂ : U32 → Option (Var n₂)}
    (hφ : ∀ fv v, φ₁ fv = some v → φ₂ fv = some (ρ v)) :
    ∀ (qs : List (U32 × RawTerm)) (clos clos' : List U32) (Δpre : Metalean.Ctx L.ζ L.ps.length n₁ (n₁ + clos.length))
      (Δ : Metalean.Ctx L.ζ L.ps.length (n₁ + clos.length) (n₁ + clos'.length)) {m' : Nat}
      (Ξ' : Leap.EndStatement.LocalContext L.ζ L.ps.length (n₁ + clos'.length) m'),
      BindRawDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup φ₁ clos (varTele (Γ₁ ++ Δpre)) qs clos' Δ Ξ' →
      L.E[(Γ₁ ++ Δpre) ++ Δ] ⊢ ok → clos.Nodup →
      (∀ q ∈ qs, q.2.maxBound = 0) → (∀ q ∈ qs, φ₂ q.1 = none) →
      ∃ Δ' : Metalean.Ctx L.ζ L.ps.length (n₂ + clos.length) (n₂ + clos'.length),
        BindRawDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup φ₂ clos
          (varTele (Γ₂ ++ Ctx.substN (fun v => Expr.var (ρ v)) clos.length Δpre)) qs clos' Δ'
          (varTele (Γ₂ ++ Ctx.substN (fun v => Expr.var (ρ v)) clos'.length (Δpre ++ Δ)))
  | [], clos, clos', Δpre, Δ, _, Ξ', h, _, _, _, _ => by
    cases h
    exact ⟨.nil, .nil⟩
  | (xi, rT) :: rest, clos, clos', Δpre, Δ, _, Ξ', h, hok, hnd, hmb, hfr => by
    cases h with
    | @cons _ _ _ _ _ _ ty A _ _ Δ_rest _ hxiFresh hxiNot hTyR hTyD hTyP hRest =>
    have hassoc : (Γ₁ ++ Δpre) ++ ((Tele.nil.snoc A) ++ Δ_rest) = ((Γ₁ ++ Δpre).snoc A) ++ Δ_rest := by
      rw [← Tele.append_assoc]; rfl
    rw [hassoc] at hok
    have hokA := ctxWF_append_left hok
    have hokP : L.E[Γ₁ ++ Δpre] ⊢ ok := ctxWF_append_left (Δ := Tele.nil.snoc A) hokA
    obtain ⟨u, hAu⟩ : ∃ u, L.E[Γ₁ ++ Δpre] ⊢ A : .sort u := by cases hokA with | snoc _ hA => exact hA
    have hφ' : ∀ fv v, extendFreeStack φ₁ clos fv = some v →
        extendFreeStack φ₂ clos fv = some (ρ.liftN clos.length v) := by
      intro fv v hv
      by_cases hm : fv ∈ clos
      · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
        rw [extendFreeStack_getElem φ₁ clos hnd j hj] at hv
        cases hv
        rw [extendFreeStack_getElem φ₂ clos hnd j hj]
        congr 1
        apply Fin.ext
        rw [ren_liftN_val]
        simp only
        split
        · omega
        · omega
      · rw [extendFreeStack_not_mem φ₁ clos fv hm] at hv
        rw [extendFreeStack_not_mem φ₂ clos fv hm]
        cases hP : φ₁ fv with
        | none => rw [hP] at hv; cases hv
        | some w =>
          rw [hP] at hv
          cases hv
          rw [hφ fv w hP]
          simp only [Option.map_some, Option.some.injEq]
          apply Fin.ext
          rw [ren_liftN_val]
          simp [w.isLt]
    obtain ⟨hA', hpA'⟩ := exprDenotes_rename_base (Δ := Δpre) ρ hρ (teleWF_of_ok hokP) hokP hTyD hTyP hTyR
      (hmb _ List.mem_cons_self) ⟨_, hAu⟩ hφ'
    have hσeq : A.subst (Subst.liftN (fun v => Expr.var (ρ v) : Subst L.ζ L.ps.length n₁ n₂) clos.length) =
        A.rename (ρ.liftN clos.length) := by
      rw [Subst.liftN_vars, Expr.subst_vars]
    obtain ⟨Δ'r, hbindR⟩ := bindRaw_rename_base ρ hρ hφ rest (xi :: clos) clos' (Δpre.snoc A) Δ_rest Ξ' hRest hok
      (List.nodup_cons.mpr ⟨hxiNot, hnd⟩) (fun q hq => hmb q (List.mem_cons_of_mem _ hq))
      (fun q hq => hfr q (List.mem_cons_of_mem _ hq))
    have hΞ : Ctx.substN (fun v => Expr.var (ρ v) : Subst L.ζ L.ps.length n₁ n₂) (xi :: clos).length (Δpre.snoc A) =
        (Ctx.substN (fun v => Expr.var (ρ v) : Subst L.ζ L.ps.length n₁ n₂) clos.length Δpre).snoc
          (A.rename (ρ.liftN clos.length)) := by
      rw [← hσeq]; rfl
    rw [hΞ] at hbindR
    have hΔeq : Δpre ++ ((Tele.nil.snoc A) ++ Δ_rest) = Δpre.snoc A ++ Δ_rest := by
      rw [← Tele.append_assoc]; rfl
    refine ⟨(Tele.nil.snoc (A.rename (ρ.liftN clos.length))) ++ Δ'r, ?_⟩
    rw [hΔeq]
    exact .cons (hfr _ List.mem_cons_self) hxiNot hTyR hA' hpA' hbindR







/-- A local found by `freeMapOfList` is the list's local at the found position. -/
theorem freeMapOfList_spec {k : Nat} {qs : List (U32 × RawTerm)} (hlen : qs.length = k) {fv : U32} {v : Var k}
    (h : freeMapOfList qs hlen fv = some v) : (qs[v.val]'(by omega)).1 = fv := by
  unfold freeMapOfList at h
  split at h
  · rename_i j hj
    split at h
    · cases h
      obtain ⟨_, hp, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hj
      exact of_decide_eq_true hp
    · cases h
  · cases h

/-- Instantiating a term whose spine has a constant head leaves a spine with that head only if the term's own
spine has it. -/
theorem spine_const_of_substBlock (args : List RawTerm) (hargs : ∀ a ∈ args, ∃ fv, a = .free fv) (d : Nat)
    {n : U32} {us : List U32} :
    ∀ (r : RawTerm), (RawTerm.spine (r.substBlock args d)).1 = .const n us → (RawTerm.spine r).1 = .const n us
  | .app f a, h => by
    simp only [RawTerm.substBlock, RawTerm.spine] at h ⊢
    exact spine_const_of_substBlock args hargs d f h
  | .const _ _, h => by simpa [RawTerm.substBlock, RawTerm.spine] using h
  | .bound i, h => by
    simp only [RawTerm.substBlock] at h
    split at h
    · simp [RawTerm.spine] at h
    · split at h
      · rename_i hi
        obtain ⟨fv, hfv⟩ := hargs _ (List.getElem_mem (by omega : args.length - 1 - (i - d) < args.length))
        rw [hfv] at h; simp [RawTerm.shift, RawTerm.spine] at h
      · simp [RawTerm.spine] at h
  | .free _, h | .sort _, h | .natLit _, h | .strLit _, h | .lam _ _, h | .pi _ _, h
  | .letE _ _ _, h | .proj _ _ _, h => by simp [RawTerm.substBlock, RawTerm.spine] at h







/-- A substitution typed against a context is typed against any entrywise convertible one. -/
theorem substWF_of_ctxEquiv {ζ : Sigs} {E : Env ζ} {ℓ n m : Nat} {Δ P : Metalean.Ctx ζ ℓ 0 n}
    {Γ₂ : Metalean.Ctx ζ ℓ 0 m} (h : CtxEquiv E Δ P) {σ : Subst ζ ℓ n m} (hσ : E[Γ₂] ⊢ σ ⊣ P) :
    E[Γ₂] ⊢ σ ⊣ Δ := fun v => by
  have hg := typeEq_ctxEquiv_toRight h (ctxEquiv_get_eq h v)
  have hs := TypeEq.substitution hσ hg
  exact hs.symm.conv (hσ v)


theorem foldl_app_rename {ζ : Sigs} {ℓ m n : Nat} (ρ : Ren m n) :
    ∀ (args : List (Expr ζ ℓ m)) (h : Expr ζ ℓ m),
      (args.foldl .app h).rename ρ = (args.map (·.rename ρ)).foldl .app (h.rename ρ)
  | [], _ => rfl
  | a :: rest, h => by
    simp only [List.foldl_cons, List.map_cons]
    rw [foldl_app_rename ρ rest (.app h a)]
    rfl








end Layered.Check
