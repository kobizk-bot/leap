import Layered.Check.RecursorIH

/-!
# A Recorded Shape's Body

The positivity check records a recursive field's shape as a Π over the locals opened before the field and the
field's own argument locals, ending in the field's family. Past the locals opened before the field, the shape is a Π
over the argument locals; when each argument's type reads as the next entry of a target telescope, the argument
locals bind as a telescope convertible to it.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Metalean CategoryTheory
open Metalean.Checker.Value
open Leap.EndStatement
  (Occurrence RoleCoord IndBlockDecor BindingTable LocalContext ExprDenotes liftFree arenaCell UnivDenotes)
open Leap.Refinement.Fixpoint Leap.Refinement.Terms Leap.Refinement.Levels
open Layered.Terms Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound
open Leap.SessionTheory (CtxEquiv ctxEquiv_refl ctxEquiv_toLeft ctxEquiv_wf_left ctxEquiv_symm typeEq_ctxEquiv_toLeft)

namespace Layered.Check

/-- A local the stack map leaves unmapped is neither stacked nor mapped by the base. -/
theorem extendFreeStack_eq_none {k : Nat} {φ₀ : U32 → Option (Var k)} :
    ∀ {clos : List U32} {x : U32}, extendFreeStack φ₀ clos x = none → x ∉ clos ∧ φ₀ x = none
  | [], _, h => ⟨List.not_mem_nil, h⟩
  | y :: ys, x, h => by
    simp only [extendFreeStack, extendFree] at h
    split at h
    · cases h
    · rename_i hne
      have h' : extendFreeStack φ₀ ys x = none := by
        simp only [liftFree, Option.map_eq_none_iff] at h; exact h
      obtain ⟨h1, h2⟩ := extendFreeStack_eq_none h'
      exact ⟨fun hm => (List.mem_cons.mp hm).elim (fun he => hne he) h1, h2⟩

/-- **Locals read against a target.** Locals whose types read as the entries of `X` over `P` bind over any frame `Γ`
entrywise convertible to `P` as a telescope `Δ` with `Γ ++ Δ` entrywise convertible to `P ++ X`. -/
theorem LocalsRead.bind {L : LogicalWorld} {k : Nat} {φ₀ : U32 → Option (Var k)} :
    ∀ (qs : List (U32 × RawTerm)) {clos : List U32} {P : Metalean.Ctx L.ζ L.ps.length 0 (k + clos.length)}
      {m : Nat} {X : Metalean.Ctx L.ζ L.ps.length (k + clos.length) m},
      LocalsRead L (extendFreeStack φ₀ clos) P qs X →
      ∀ (Γ : Metalean.Ctx L.ζ L.ps.length 0 (k + clos.length)), L.E[Γ] ⊢ ok → CtxEquiv L.E Γ P → L.E[P] ⊢ ok →
      ∃ (clos' : List U32) (hm : m = k + clos'.length)
        (Δ : Metalean.Ctx L.ζ L.ps.length (k + clos.length) (k + clos'.length)),
        clos' = (qs.map (·.1)).reverse ++ clos ∧
        BindRawDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup φ₀ clos (varTele Γ) qs clos' Δ
          (varTele (Γ ++ Δ)) ∧
        L.E[Γ ++ Δ] ⊢ ok ∧ CtxEquiv L.E (Γ ++ Δ) (P ++ (hm ▸ X))
  | [], clos, P, m, X, h => by
    intro Γ hΓ hΓP _
    cases h
    exact ⟨clos, rfl, .nil, by simp, .nil, hΓ, hΓP⟩
  | q :: rest, clos, P, m, X, h => by
    intro Γ hΓ hΓP hP
    cases h with
    | @cons _ _ _ _ _ A _ X' hty hfr hrest =>
    obtain ⟨hnot, hfr0⟩ := extendFreeStack_eq_none hfr
    obtain ⟨h, A', hR, hD, hPj, hEq⟩ := hty
    obtain ⟨u, hAu⟩ := hEq.left
    have hD' := exprDenotes_ctxEquiv_toLeft (Ξ₁ := varTele Γ) hD (by rw [varTele_letSubst, varTele_letSubst])
      (by rw [varTele_toCtx, varTele_toCtx]; exact hΓP) (by rw [varTele_toCtx]; exact hP)
      ⟨_, by rw [varTele_toCtx, varTele_letSubst, Expr.subst_id]; exact hAu⟩
    have hAΓ : L.E[Γ] ⊢ A' : .sort u := ctxEquiv_toLeft hΓP hAu
    have hΓA : L.E[Γ.snoc A'] ⊢ ok := .snoc hΓ ⟨u, hAΓ⟩
    have hAeq : L.E[Γ] ⊢ A' ≡ A typ := typeEq_ctxEquiv_toLeft hΓP hEq
    have hPA : L.E[P.snoc A] ⊢ ok := by
      obtain ⟨v, hv⟩ := hEq.right
      exact .snoc hP ⟨v, hv⟩
    obtain ⟨clos', hm, Δr, hclos', hb, hok, hctx⟩ :=
      LocalsRead.bind (φ₀ := φ₀) rest (clos := q.1 :: clos) hrest (Γ.snoc A') hΓA (.snoc hΓP hAeq) hPA
    subst hm
    have hassoc : Γ ++ ((Tele.nil.snoc A') ++ Δr) = (Γ.snoc A') ++ Δr := by
      rw [← Tele.append_assoc]; rfl
    have hassocP : P ++ ((Tele.nil.snoc A) ++ X') = (P.snoc A) ++ X' := by
      rw [← Tele.append_assoc]; rfl
    refine ⟨clos', rfl, (Tele.nil.snoc A') ++ Δr, by rw [hclos']; simp, ?_, ?_, ?_⟩
    · rw [hassoc]
      exact .cons hfr0 hnot hR hD' hPj hb
    · rw [hassoc]; exact hok
    · rw [hassoc]
      simpa [hassocP] using hctx



/-- **The positivity walk's final free map is a stack map.** A map sending the walk's locals `qs` to the variables
after `n` and every other local to its base reading under the stack map over `clos` is the stack map over the locals
and then `clos`. -/
theorem stack_map_of_walk {k₀ : Nat} (φ₀ : U32 → Option (Var k₀)) (clos : List U32) (qs : List (U32 × RawTerm))
    (hnd : ((qs.map (·.1)).reverse ++ clos).Nodup)
    {φF : U32 → Option (Var (k₀ + clos.length + qs.length))}
    (hMap : ∀ (j : Nat) (hj : j < qs.length), φF (qs[j]'hj).1 = some ⟨k₀ + clos.length + j, by omega⟩)
    (hOut : ∀ fv, (∀ (j : Nat) (hj : j < qs.length), (qs[j]'hj).1 ≠ fv) →
      φF fv = liftFreeN qs.length (extendFreeStack φ₀ clos) fv)
    (h : k₀ + clos.length + qs.length = k₀ + ((qs.map (·.1)).reverse ++ clos).length) (fv : U32) :
    (φF fv).map (Fin.cast h) = extendFreeStack φ₀ ((qs.map (·.1)).reverse ++ clos) fv := by
  by_cases hm : ∃ (j : Nat) (hj : j < qs.length), (qs[j]'hj).1 = fv
  · obtain ⟨j, hj, rfl⟩ := hm
    rw [hMap j hj]
    have hidx : ((qs.map (·.1)).reverse ++ clos)[qs.length - 1 - j]'(by simp; omega) = (qs[j]'hj).1 := by
      rw [List.getElem_append_left (by simp; omega), List.getElem_reverse]
      have hix : qs.length - 1 - (qs.length - 1 - j) = j := by omega
      simp [hix]
    rw [← hidx, extendFreeStack_getElem φ₀ _ hnd _ (by simp; omega)]
    simp only [Option.map_some, Option.some.injEq]
    apply Fin.ext
    simp only [Fin.val_cast, List.length_append, List.length_reverse, List.length_map]
    omega
  · have hnot : ∀ (j : Nat) (hj : j < qs.length), (qs[j]'hj).1 ≠ fv := fun j hj he => hm ⟨j, hj, he⟩
    rw [hOut fv hnot, liftFreeN_apply]
    have hfvS : fv ∉ (qs.map (·.1)).reverse := by
      intro hmem
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hmem)
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
      exact hnot j hj rfl
    rw [extendFreeStack_append_lift φ₀ _ clos hfvS, Option.map_map]
    rfl


/-- **A recorded shape's body, read.** The body of a shape past the locals `q0` opened before its field, a binder
list over the field's argument locals `qsP` closing the family `raw'`, reads over a frame `Γ` for `q0` as a type
convertible to `Δ_rec.pi efR'` when the argument locals' types read as the entries of `Δ_rec` and the family's
handle reads as `efR'`. -/
theorem shape_tail_read {L : LogicalWorld} {q0 qsP : List (U32 × RawTerm)}
    {Γ : Metalean.Ctx L.ζ L.ps.length 0 (0 + ((q0.map (·.1)).reverse).length)} (hΓ : L.E[Γ] ⊢ ok)
    (hnd : ((qsP.map (·.1)).reverse ++ (q0.map (·.1)).reverse).Nodup)
    {Δ_rec : Metalean.Ctx L.ζ L.ps.length (0 + ((q0.map (·.1)).reverse).length)
      (0 + ((q0.map (·.1)).reverse).length + qsP.length)}
    (hLR : LocalsRead L (extendFreeStack (k := 0) (fun _ => none) ((q0.map (·.1)).reverse)) Γ qsP Δ_rec)
    {φF : U32 → Option (Var (0 + ((q0.map (·.1)).reverse).length + qsP.length))}
    (hMap : ∀ (j : Nat) (hj : j < qsP.length),
      φF (qsP[j]'hj).1 = some ⟨0 + ((q0.map (·.1)).reverse).length + j, by omega⟩)
    (hOut : ∀ fv, (∀ (j : Nat) (hj : j < qsP.length), (qsP[j]'hj).1 ≠ fv) →
      φF fv = liftFreeN qsP.length (extendFreeStack (k := 0) (fun _ => none) ((q0.map (·.1)).reverse)) fv)
    {ef : U32} {raw' : RawTerm} {efR' : Expr L.ζ L.ps.length (0 + ((q0.map (·.1)).reverse).length + qsP.length)}
    (hRf : RawTermDenotes L.nodes ef raw')
    (hDf : ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (varTele (Γ ++ Δ_rec)) φF ef efR')
    (hPf : ExprProjTeleOK L.E L.B L.nodes ef efR') (hTyf : L.E[Γ ++ Δ_rec] ⊢ efR' typ)
    {c' : U32} (hc' : RawTermDenotes L.nodes c' (closeStack (bindRaw false qsP raw') ((q0.map (·.1)).reverse) 0)) :
    ∃ T : Expr L.ζ L.ps.length (0 + ((q0.map (·.1)).reverse).length),
      ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (varTele Γ) (fun _ => none) c' T ∧
      ExprProjTeleOK L.E L.B L.nodes c' T ∧ L.E[Γ] ⊢ T ≡ Δ_rec.pi efR' typ := by
  obtain ⟨clos', hm, Δ, hclos', hbind, hok, hctx⟩ :=
    LocalsRead.bind (k := 0) (φ₀ := fun _ => none) qsP (clos := (q0.map (·.1)).reverse) hLR Γ hΓ
      (ctxEquiv_refl hΓ) hΓ
  subst hclos'
  have hcx : Γ ++ (hm ▸ Δ_rec) = ctxRecast rfl hm (Γ ++ Δ_rec) := by
    rw [ctxRecast_append rfl hm]; rfl
  have hctx' : CtxEquiv L.E (Γ ++ Δ) (Γ ++ teleRecast rfl hm Δ_rec) := hctx
  rw [hcx] at hctx
  have hmap := funext (stack_map_of_walk (fun _ => none) ((q0.map (·.1)).reverse) qsP hnd hMap hOut hm)
  have hD1 := exprDenotes_recast hm hDf
  rw [hmap] at hD1
  have hTy1 := hTyf
  obtain ⟨u, hu⟩ := hTy1
  have hu1 := typing_recast' hm hu
  rw [exprRecast_sort] at hu1
  have hD2 := exprDenotes_ctxEquiv_toLeft (Ξ₁ := varTele (Γ ++ Δ)) hD1
    (by rw [varTele_letSubst, varTele_letSubst]) (by rw [varTele_toCtx, varTele_toCtx]; exact hctx)
    (by rw [varTele_toCtx]; exact ctxEquiv_wf_left (ctxEquiv_symm hctx) hok)
    ⟨_, by rw [varTele_toCtx, varTele_letSubst, Expr.subst_id]; exact hu1⟩
  have hndS : ((q0.map (·.1)).reverse).Nodup := (List.nodup_append.mp hnd).2.1
  have hcont : ∀ {e_body : U32}, RawTermDenotes L.nodes e_body
      (closeStack raw' ((qsP.map (·.1)).reverse ++ (q0.map (·.1)).reverse) 0) →
      ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (varTele (Γ ++ Δ))
        (liftFreeN ((qsP.map (·.1)).reverse ++ (q0.map (·.1)).reverse).length (fun _ => none)) e_body
        (exprRecast rfl hm efR') ∧
      ExprProjTeleOK L.E L.B L.nodes e_body (exprRecast rfl hm efR') :=
    fun he => exprDenotes_closeStack (fun _ _ => rfl) hnd hD2 (exprProjTeleOK_recast hm hPf) hRf he
  have hread := exprDenotes_bindRaw_stack false hbind (fun _ _ => rfl) hndS hcont hc'
  simp only [Bool.false_eq_true, ↓reduceIte] at hread
  rw [liftFreeN_none'] at hread
  refine ⟨_, hread.1, hread.2, ?_⟩
  have hBB : L.E[Γ ++ Δ] ⊢ exprRecast rfl hm efR' ≡ exprRecast rfl hm efR' typ :=
    IsType.typeEq ⟨_, ctxEquiv_toLeft hctx hu1⟩
  have h := relPi_congr L.hE Δ (teleRecast rfl hm Δ_rec) hctx' hok hBB
  rw [pi_teleRecast] at h
  exact h


/-- A peeled Π chain has a handle under any handle of the chain. -/
theorem PeelRaw.handle {nodes : Nat → Option expr_ast.Node} {r r' : RawTerm} {n : Nat} (hp : PeelRaw r n r') :
    ∀ {h : U32}, RawTermDenotes nodes h r → ∃ h', RawTermDenotes nodes h' r' := by
  induction hp with
  | zero => exact fun hr => ⟨_, hr⟩
  | succ _ ih =>
    intro h hr
    cases hr with
    | pi _ _ hb => exact ih hb

/-- **A recorded shape's body.** A shape over the locals `q0` and the argument locals `qsP` has, past `q0`, the
argument binder list with `q0` closed. -/
theorem shape_tail_handle {nodes : Nat → Option expr_ast.Node} {q0 qsP : List (U32 × RawTerm)} {raw' : RawTerm}
    {i3 : U32} (hi3 : RawTermDenotes nodes i3 (bindRaw false (q0 ++ qsP) raw')) :
    PeelRaw (bindRaw false (q0 ++ qsP) raw') q0.length
        (closeStack (bindRaw false qsP raw') ((q0.map (·.1)).reverse) 0) ∧
      ∃ c', RawTermDenotes nodes c' (closeStack (bindRaw false qsP raw') ((q0.map (·.1)).reverse) 0) := by
  have hp := peelRaw_bindRaw (bindRaw false qsP raw') q0 List.nil
  simp only [closeStack, List.append_nil] at hp
  rw [← bindRaw_append] at hp
  exact ⟨hp, hp.handle hi3⟩

/-- `freeMapOfList` over pairwise distinct locals is their stack map. -/
theorem freeMapOfList_stack {qs : List (U32 × RawTerm)} {k : Nat} (hlen : qs.length = k)
    (hpw : qs.Pairwise (fun a b => a.1.val < b.1.val)) (h : k = 0 + ((qs.map (·.1)).reverse).length) (fv : U32) :
    (freeMapOfList qs hlen fv).map (Fin.cast h) = extendFreeStack (k := 0) (fun _ => none) ((qs.map (·.1)).reverse) fv := by
  have hnd : ((qs.map (·.1)).reverse).Nodup := by
    rw [List.nodup_reverse]
    exact List.pairwise_map.mpr (hpw.imp fun hlt he => by rw [he] at hlt; exact Nat.lt_irrefl _ hlt)
  by_cases hm : ∃ (j : Nat) (hj : j < qs.length), (qs[j]'hj).1 = fv
  · obtain ⟨j, hj, rfl⟩ := hm
    rw [freeMapOfList_getElem hlen hpw j (by omega)]
    have hidx : ((qs.map (·.1)).reverse)[qs.length - 1 - j]'(by simp; omega) = (qs[j]'hj).1 := by
      rw [List.getElem_reverse]
      have hix : qs.length - 1 - (qs.length - 1 - j) = j := by omega
      simp [hix]
    rw [← hidx, extendFreeStack_getElem _ _ hnd _ (by simp; omega)]
    simp only [Option.map_some, Option.some.injEq]
    apply Fin.ext
    simp only [Fin.val_cast, List.length_reverse, List.length_map]
    omega
  · have hnot : fv ∉ (qs.map (·.1)).reverse := by
      intro hmem
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hmem)
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
      exact hm ⟨j, hj, rfl⟩
    rw [extendFreeStack_not_mem _ _ _ hnot]
    cases hf : freeMapOfList qs hlen fv with
    | none => rfl
    | some v =>
      exact absurd ⟨v.val, by omega, freeMapOfList_spec hlen hf⟩ hm


end Layered.Check
