import Layered.Check.RecursorBridge

/-!
# Assembling a Recursor Row's Reading

A generated recursor row's type `recTyRaw` binds, in order, the parameter, motive, minor premise, index and major
premise locals over the motive applied to the indices and the major premise. Its reading is the nested Π over the
readings of these five binder lists, each read over the binders before it, over the reading of the body.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Metalean CategoryTheory
open Metalean.Checker.Value
open Leap.EndStatement
  (Occurrence RoleCoord IndBlockDecor BindingTable LocalContext ExprDenotes liftFree
    denoteCoord litC litN litL litS fixedSpellings arenaCell UnivDenotes)
open Leap.Refinement.Fixpoint Leap.Refinement.Terms Leap.Refinement.Levels
open Layered.Terms Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound

namespace Layered.Check

/-- A binder list stacks its locals, most recent first, on the locals before it. -/
theorem BindRawDenotes.clos_eq {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ}
    {pre : punitEnv.as ⟶ E.as} {B : BindingTable E pre}
    {nodes : Nat → Option expr_ast.Node} {levels : Nat → Option level_ast.Univ}
    {ps : List U32} {hnodup : ps.Nodup} {k : Nat} {φ₀ : U32 → Option (Var k)}
    {m m' : Nat} {clos clos' : List U32} {Ξ : Leap.EndStatement.LocalContext ζ ps.length (k + clos.length) m}
    {xs : List (U32 × RawTerm)} {Δ : Metalean.Ctx ζ ps.length (k + clos.length) (k + clos'.length)}
    {Ξ' : Leap.EndStatement.LocalContext ζ ps.length (k + clos'.length) m'}
    (h : BindRawDenotes E K B nodes levels ps hnodup φ₀ clos Ξ xs clos' Δ Ξ') :
    clos' = (xs.map (·.1)).reverse ++ clos := by
  induction h with
  | nil => rfl
  | cons _ _ _ _ _ _ ih => rw [ih]; simp

/-- A stacked local, closed, reads as its stack variable. -/
theorem exprDenotes_closeStack_free {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ}
    {pre : punitEnv.as ⟶ E.as} {B : BindingTable E pre}
    {nodes : Nat → Option expr_ast.Node} {levels : Nat → Option level_ast.Univ}
    {ps : List U32} {hnodup : ps.Nodup} {k m : Nat} (φ₀ : U32 → Option (Var k))
    {clos : List U32} (hnd : clos.Nodup) {Ξ : Leap.EndStatement.LocalContext ζ ps.length (k + clos.length) m}
    {x : U32} (hx : x ∈ clos) {v : Var (k + clos.length)} (hv : extendFreeStack φ₀ clos x = some v)
    {e : U32} (he : RawTermDenotes nodes e (closeStack (.free x) clos 0)) :
    ExprDenotes E K B nodes levels ps hnodup Ξ (liftFreeN clos.length φ₀) e (.var v) ∧
    ExprProjTeleOK E B nodes e (.var (ℓ := ps.length) v) := by
  obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hx
  rw [closeStack_free_getElem hnd 0 p hp, Nat.zero_add] at he
  rw [extendFreeStack_getElem φ₀ clos hnd p hp] at hv
  cases hv
  cases he with
  | bound hc => exact ⟨.bound (by omega) hc, .bound hc⟩


/-- The body of a recursor's type: the motive applied to the index locals, applied to the major premise. -/
def recBodyRaw (iq : List (U32 × RawTerm) × (U32 × RawTerm) × (U32 × RawTerm)) : RawTerm :=
  .app ((iq.1.map fun q => RawTerm.free q.1).foldl .app (.free iq.2.2.1)) (.free iq.2.1.1)

/-- **A recursor row's type.** `recTyRaw` reads as the nested Π over the readings of its five binder lists, each
read over the lists before it, over the body's reading. -/
theorem recTyRaw_read {L : LogicalWorld} {Pv Mv Miv : List (U32 × RawTerm)}
    {iq : List (U32 × RawTerm) × (U32 × RawTerm) × (U32 × RawTerm)}
    {c1 c2 c3 c4 c5 : List U32} {m1 m2 m3 m4 m5 : Nat}
    {Δ1 : Metalean.Ctx L.ζ L.ps.length 0 (0 + c1.length)}
    {Δ2 : Metalean.Ctx L.ζ L.ps.length (0 + c1.length) (0 + c2.length)}
    {Δ3 : Metalean.Ctx L.ζ L.ps.length (0 + c2.length) (0 + c3.length)}
    {Δ4 : Metalean.Ctx L.ζ L.ps.length (0 + c3.length) (0 + c4.length)}
    {Δ5 : Metalean.Ctx L.ζ L.ps.length (0 + c4.length) (0 + c5.length)}
    {Ξ1 : Leap.EndStatement.LocalContext L.ζ L.ps.length (0 + c1.length) m1} {Ξ2 : Leap.EndStatement.LocalContext L.ζ L.ps.length (0 + c2.length) m2}
    {Ξ3 : Leap.EndStatement.LocalContext L.ζ L.ps.length (0 + c3.length) m3} {Ξ4 : Leap.EndStatement.LocalContext L.ζ L.ps.length (0 + c4.length) m4}
    {Ξ5 : Leap.EndStatement.LocalContext L.ζ L.ps.length (0 + c5.length) m5}
    (h1 : BindRawDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (k := 0) (fun _ => none) List.nil .nil Pv
      c1 Δ1 Ξ1)
    (h2 : BindRawDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (k := 0) (fun _ => none) c1 Ξ1 Mv c2 Δ2 Ξ2)
    (h3 : BindRawDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (k := 0) (fun _ => none) c2 Ξ2 Miv c3 Δ3 Ξ3)
    (h4 : BindRawDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (k := 0) (fun _ => none) c3 Ξ3 iq.1 c4 Δ4 Ξ4)
    (h5 : BindRawDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (k := 0) (fun _ => none) c4 Ξ4 ([iq.2.1]) c5
      Δ5 Ξ5)
    (hnd : c5.Nodup) {b' : Expr L.ζ L.ps.length (0 + c5.length)}
    (hb : ∀ {eb : U32}, RawTermDenotes L.nodes eb (closeStack (recBodyRaw iq) c5 0) →
      ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ5 (fun _ => none) eb b' ∧
      ExprProjTeleOK L.E L.B L.nodes eb b')
    {e : U32} (he : RawTermDenotes L.nodes e (recTyRaw Pv Mv Miv iq)) :
    ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) e
      (Δ1.pi (Δ2.pi (Δ3.pi (Δ4.pi (Δ5.pi b'))))) ∧
    ExprProjTeleOK L.E L.B L.nodes e (Δ1.pi (Δ2.pi (Δ3.pi (Δ4.pi (Δ5.pi b'))))) := by
  have n4 : c4.Nodup := by rw [h5.clos_eq] at hnd; exact hnd.of_append_right
  have n3 : c3.Nodup := by rw [h4.clos_eq] at n4; exact n4.of_append_right
  have n2 : c2.Nodup := by rw [h3.clos_eq] at n3; exact n3.of_append_right
  have n1 : c1.Nodup := by rw [h2.clos_eq] at n2; exact n2.of_append_right
  have k5 : ∀ {eb : U32}, RawTermDenotes L.nodes eb (closeStack (bindRaw false ([iq.2.1]) (recBodyRaw iq)) c4 0) →
      ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ4 (liftFreeN c4.length (fun _ => none)) eb
        (Δ5.pi b') ∧ ExprProjTeleOK L.E L.B L.nodes eb (Δ5.pi b') := fun {eb} heb => by
    have h := exprDenotes_bindRaw_stack false h5 (fun _ _ => rfl) n4
      (fun {e'} he' => by rw [liftFreeN_none']; exact hb he') heb
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    exact h
  have k4 : ∀ {eb : U32}, RawTermDenotes L.nodes eb
      (closeStack (bindRaw false iq.1 (bindRaw false ([iq.2.1]) (recBodyRaw iq))) c3 0) →
      ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ3 (liftFreeN c3.length (fun _ => none)) eb
        (Δ4.pi (Δ5.pi b')) ∧ ExprProjTeleOK L.E L.B L.nodes eb (Δ4.pi (Δ5.pi b')) := fun {eb} heb => by
    have h := exprDenotes_bindRaw_stack false h4 (fun _ _ => rfl) n3 k5 heb
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    exact h
  have k3 : ∀ {eb : U32}, RawTermDenotes L.nodes eb
      (closeStack (bindRaw false Miv (bindRaw false iq.1 (bindRaw false ([iq.2.1]) (recBodyRaw iq)))) c2 0) →
      ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ2 (liftFreeN c2.length (fun _ => none)) eb
        (Δ3.pi (Δ4.pi (Δ5.pi b'))) ∧ ExprProjTeleOK L.E L.B L.nodes eb (Δ3.pi (Δ4.pi (Δ5.pi b'))) :=
    fun {eb} heb => by
      have h := exprDenotes_bindRaw_stack false h3 (fun _ _ => rfl) n2 k4 heb
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      exact h
  have k2 : ∀ {eb : U32}, RawTermDenotes L.nodes eb
      (closeStack (bindRaw false Mv (bindRaw false Miv (bindRaw false iq.1 (bindRaw false ([iq.2.1])
        (recBodyRaw iq))))) c1 0) →
      ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ1 (liftFreeN c1.length (fun _ => none)) eb
        (Δ2.pi (Δ3.pi (Δ4.pi (Δ5.pi b')))) ∧
      ExprProjTeleOK L.E L.B L.nodes eb (Δ2.pi (Δ3.pi (Δ4.pi (Δ5.pi b')))) := fun {eb} heb => by
    have h := exprDenotes_bindRaw_stack false h2 (fun _ _ => rfl) n1 k3 heb
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    exact h
  have h := exprDenotes_bindRaw_stack false h1 (fun _ h => by cases h) List.nodup_nil k2 he
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  exact h


theorem closeStack_foldl_app (clos : List U32) (D : Nat) :
    ∀ (args : List RawTerm) (h : RawTerm),
      closeStack (args.foldl .app h) clos D = (args.map (closeStack · clos D)).foldl .app (closeStack h clos D)
  | [], _ => rfl
  | a :: args, h => by
    simp only [List.foldl_cons, List.map_cons]
    rw [closeStack_foldl_app clos D args (.app h a), closeStack_app]

theorem mem_of_extendFreeStack_none {clos : List U32} {x : U32} {v : Var (0 + clos.length)}
    (h : extendFreeStack (k := 0) (fun _ => none) clos x = some v) : x ∈ clos := by
  by_contra hx
  rw [extendFreeStack_not_mem _ clos x hx] at h
  cases h

/-- **A recursor's body.** Closed over the recursor's locals, the motive local applied to the index locals and the
major premise reads as the motive's variable applied to the index variables and the major premise's variable. -/
theorem recBody_read {L : LogicalWorld} {iq : List (U32 × RawTerm) × (U32 × RawTerm) × (U32 × RawTerm)}
    {c5 : List U32} (hnd : c5.Nodup) {m5 : Nat} {Ξ5 : Leap.EndStatement.LocalContext L.ζ L.ps.length (0 + c5.length) m5}
    {vM vMaj : Var (0 + c5.length)} {vs : List (Var (0 + c5.length))}
    (hM : extendFreeStack (k := 0) (fun _ => none) c5 iq.2.2.1 = some vM)
    (hMaj : extendFreeStack (k := 0) (fun _ => none) c5 iq.2.1.1 = some vMaj)
    (hvs : List.Forall₂ (fun q v => extendFreeStack (k := 0) (fun _ => none) c5 q.1 = some v) iq.1 vs) :
    ∀ {eb : U32}, RawTermDenotes L.nodes eb (closeStack (recBodyRaw iq) c5 0) →
      ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ5 (fun _ => none) eb
        (.app ((vs.map Expr.var).foldl .app (.var vM)) (.var vMaj)) ∧
      ExprProjTeleOK L.E L.B L.nodes eb
        (.app ((vs.map Expr.var).foldl .app (.var vM)) (.var vMaj) : Expr L.ζ L.ps.length (0 + c5.length)) := by
  intro eb heb
  have hfree : ∀ {x : U32} {v : Var (0 + c5.length)}, extendFreeStack (k := 0) (fun _ => none) c5 x = some v →
      ∀ u, RawTermDenotes L.nodes u (closeStack (.free x) c5 0) →
        ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ5 (fun _ => none) u (.var v) ∧
        ExprProjTeleOK L.E L.B L.nodes u (.var (ℓ := L.ps.length) v) := by
    intro x v hv u hu
    have h := exprDenotes_closeStack_free (E := L.E) (K := .all) (B := L.B) (levels := L.srcLevels)
      (hnodup := L.hnodup) (Ξ := Ξ5) (fun _ => none) hnd (mem_of_extendFreeStack_none hv) hv hu
    rw [liftFreeN_none'] at h
    exact h
  unfold recBodyRaw at heb
  rw [closeStack_app, closeStack_foldl_app, List.map_map] at heb
  cases heb with
  | app hc hf ha =>
    have hargs : List.Forall₂ (fun r a' => ∀ u, RawTermDenotes L.nodes u r →
        ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ5 (fun _ => none) u a' ∧
        ExprProjTeleOK L.E L.B L.nodes u a')
        (iq.1.map ((closeStack · c5 0) ∘ fun q => RawTerm.free q.1)) (vs.map Expr.var) := by
      rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      exact hvs.imp fun q v hv => hfree hv
    obtain ⟨hdf, hpf⟩ := exprDenotes_foldl_app_of_raw hargs (fun u hu => hfree hM u hu) hf
    obtain ⟨hda, hpa⟩ := hfree hMaj _ ha
    exact ⟨.app hc hdf hda, .app hc hpf hpa⟩


/-- Locals stacked above a base stack read their base locals at the same variables. -/
theorem extendFreeStack_append_lift {k : Nat} (φ₀ : U32 → Option (Var k)) (S c : List U32) {fv : U32}
    (hfv : fv ∉ S) :
    extendFreeStack φ₀ (S ++ c) fv = (extendFreeStack φ₀ c fv).map fun v => ⟨v.val, by simp; omega⟩ := by
  rw [← extendFreeStack_append_cast φ₀ c S (by simp; omega) fv, extendFreeStack_not_mem _ S fv hfv,
    Option.map_map]
  rfl

/-- A telescope whose entries are the expressions `As` over a base, each weakened past the entries before it. -/
inductive EmbTele {ζ : Sigs} {ℓ n : Nat} : List (Expr ζ ℓ n) → {m : Nat} → Metalean.Ctx ζ ℓ n m → Prop where
  | nil : EmbTele ([] : List _) (m := n) .nil
  | snoc {As : List (Expr ζ ℓ n)} {m : Nat} {Δ : Metalean.Ctx ζ ℓ n m} {A : Expr ζ ℓ n} :
      EmbTele As Δ → EmbTele (As ++ [A]) (Δ.snoc (A.rename (midRen (Tele.le Δ) 0)))

theorem subst_emb_eq_rename {ζ : Sigs} {ℓ n m : Nat} (h : n ≤ m) (A : Expr ζ ℓ n) :
    A.subst (fun v : Var n => (Expr.var ⟨v.val, by omega⟩ : Expr ζ ℓ m)) = A.rename (midRen h 0) := by
  rw [← Expr.subst_vars]
  congr 1
  funext v
  unfold midRen
  split
  · rfl
  · rename_i hv; exact absurd v.isLt (by omega)

/-- **Binders read over a base.** Binders whose types read over a base `Γ1` (its locals stacked as `c1`) read,
stacked on the base, as those readings each weakened past the binders before it. The motives read over the
parameters and the minor premises over the parameters and motives this way. -/
theorem baseBinders_read {L : LogicalWorld} {c1 : List U32} {Γ1 : Metalean.Ctx L.ζ L.ps.length 0 (0 + c1.length)} :
    ∀ (Ms : List (U32 × RawTerm)) (As : List (Expr L.ζ L.ps.length (0 + c1.length))),
      List.Forall₂ (fun q A => ∃ ty, RawTermDenotes L.nodes ty q.2 ∧
        ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (varTele Γ1)
          (extendFreeStack (k := 0) (fun _ => none) c1) ty A ∧
        ExprProjTeleOK L.E L.B L.nodes ty A ∧ q.2.maxBound = 0 ∧ L.E[Γ1] ⊢ A typ) Ms As →
      ∀ (S : List U32) (Apre : List (Expr L.ζ L.ps.length (0 + c1.length)))
        (Δpre : Metalean.Ctx L.ζ L.ps.length (0 + c1.length) (0 + (S ++ c1).length)),
        EmbTele Apre Δpre → L.E[Γ1 ++ Δpre] ⊢ ok →
        (S ++ Ms.map (·.1)).Nodup → (∀ x ∈ S ++ Ms.map (·.1), x ∉ c1) →
        ∃ (clos' : List U32) (Δ : Metalean.Ctx L.ζ L.ps.length (0 + (S ++ c1).length) (0 + clos'.length)),
          clos' = (Ms.map (·.1)).reverse ++ S ++ c1 ∧
          BindRawDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (k := 0) (fun _ => none) (S ++ c1)
            (varTele (Γ1 ++ Δpre)) Ms clos' Δ (varTele ((Γ1 ++ Δpre) ++ Δ)) ∧
          EmbTele (Apre ++ As) (Δpre ++ Δ) ∧ L.E[(Γ1 ++ Δpre) ++ Δ] ⊢ ok
  | [], [], .nil, S, Apre, Δpre, _, hok, _, _ => ⟨S ++ c1, .nil, by simp, .nil, by simpa using ‹EmbTele Apre Δpre›, hok⟩
  | q :: Ms, A :: As, .cons ⟨ty, hR, hD, hP, hmb, hA⟩ hrest, S, Apre, Δpre, hE, hok, hnd, hdisj => by
    have hnd' : (q.1 :: (S ++ Ms.map (·.1))).Nodup := List.nodup_middle.mp (by simpa using hnd)
    have hxS : q.1 ∉ S := fun hm => (List.nodup_cons.mp hnd').1 (List.mem_append_left _ hm)
    have hxc : q.1 ∉ c1 := hdisj _ (by simp)
    have hφ : ∀ fv v, extendFreeStack (k := 0) (fun _ => none) c1 fv = some v →
        extendFreeStack (k := 0) (fun _ => none) (S ++ c1) fv = some (midRen (Tele.le Δpre) 0 v) := by
      intro fv v hv
      have hfc : fv ∈ c1 := mem_of_extendFreeStack_none hv
      have hfS : fv ∉ S := fun hm => hdisj fv (List.mem_append_left _ hm) hfc
      rw [extendFreeStack_append_lift _ S c1 hfS, hv]
      simp only [Option.map_some]
      congr 1
      unfold midRen
      split
      · rfl
      · rename_i hlt; exact absurd v.isLt (by omega)
    obtain ⟨u, hu⟩ := hA
    obtain ⟨hA', hpA'⟩ := exprDenotes_weaken_mid (X := Δpre) (Δ := .nil) (k := 0) hok .nil
      (ctxWF_append_left hok) hD hP hR hmb ⟨_, hu⟩ hφ
    have hAty : L.E[Γ1 ++ Δpre] ⊢ A.rename (midRen (Tele.le Δpre) 0) typ := by
      rw [← subst_emb_eq_rename]
      exact IsType.substitution ⟨u, hu⟩ (substWF_append_weaken Γ1 Δpre hok)
    have hok' : L.E[Γ1 ++ Δpre.snoc (A.rename (midRen (Tele.le Δpre) 0))] ⊢ ok := .snoc hok hAty
    obtain ⟨clos', Δr, hclos', hbind, hemb, hokr⟩ := baseBinders_read Ms As hrest (q.1 :: S) (Apre ++ [A])
      (Δpre.snoc (A.rename (midRen (Tele.le Δpre) 0))) (.snoc hE) hok'
      hnd'
      (fun x hx => by
        rcases List.mem_append.mp hx with hx | hx
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact hxc
          · exact hdisj x (List.mem_append_left _ hx)
        · exact hdisj x (by simp [hx]))
    have hassoc : (Γ1 ++ Δpre) ++ Tele.append (Tele.nil.snoc (A.rename (midRen (Tele.le Δpre) 0))) Δr =
        Tele.append (Γ1 ++ Δpre.snoc (A.rename (midRen (Tele.le Δpre) 0))) Δr :=
      (Tele.append_assoc (Γ1 ++ Δpre) (Tele.nil.snoc (A.rename (midRen (Tele.le Δpre) 0))) Δr).symm
    refine ⟨clos', Tele.append (Tele.nil.snoc (A.rename (midRen (Tele.le Δpre) 0))) Δr, by rw [hclos']; simp,
      ?_, ?_, ?_⟩
    · rw [hassoc]
      exact .cons rfl (by simp [hxS, hxc]) hR hA' hpA' hbind
    · have h1 : Apre ++ A :: As = (Apre ++ [A]) ++ As := by simp
      have h2 : Δpre ++ Tele.append (Tele.nil.snoc (A.rename (midRen (Tele.le Δpre) 0))) Δr =
          Tele.append (Δpre.snoc (A.rename (midRen (Tele.le Δpre) 0))) Δr :=
        (Tele.append_assoc Δpre (Tele.nil.snoc (A.rename (midRen (Tele.le Δpre) 0))) Δr).symm
      rw [h1, h2]; exact hemb
    · rw [hassoc]; exact hokr


/-- A binder list read over the variables of `Γ` ends over the variables of `Γ` extended by its telescope. -/
theorem BindRawDenotes.xi_eq {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ}
    {pre : punitEnv.as ⟶ E.as} {B : BindingTable E pre}
    {nodes : Nat → Option expr_ast.Node} {levels : Nat → Option level_ast.Univ}
    {ps : List U32} {hnodup : ps.Nodup} {k : Nat} {φ₀ : U32 → Option (Var k)} :
    ∀ (xs : List (U32 × RawTerm)) (clos clos' : List U32) (Γ : Metalean.Ctx ζ ps.length 0 (k + clos.length))
      (Δ : Metalean.Ctx ζ ps.length (k + clos.length) (k + clos'.length)) {m' : Nat}
      (Ξ' : Leap.EndStatement.LocalContext ζ ps.length (k + clos'.length) m'),
      BindRawDenotes E K B nodes levels ps hnodup φ₀ clos (varTele Γ) xs clos' Δ Ξ' →
      HEq Ξ' (varTele (Γ ++ Δ))
  | [], _, _, _, _, _, _, h => by cases h; exact HEq.rfl
  | (_, _) :: rest, clos, clos', Γ, _, _, Ξ', h => by
    cases h with
    | @cons _ _ _ _ _ _ ty A _ _ Δ_rest _ _ _ _ _ _ hRest =>
    have := BindRawDenotes.xi_eq rest _ clos' (Γ.snoc A) Δ_rest Ξ' hRest
    rw [show Γ ++ ((Tele.nil.snoc A) ++ Δ_rest) = Γ.snoc A ++ Δ_rest by rw [← Tele.append_assoc]; rfl]
    exact this

/-- **The recursor's own index binders.** A family's index binders read over the parameters `Γ1` read, stacked on
the parameters extended by `X` (the motives and minor premises), as their readings weakened past `X`. -/
theorem ownIndices_read {L : LogicalWorld} {c1 S3 : List U32} {Γ1 : Metalean.Ctx L.ζ L.ps.length 0 (0 + c1.length)}
    {X : Metalean.Ctx L.ζ L.ps.length (0 + c1.length) (0 + (S3 ++ c1).length)} (hΓX : L.E[Γ1 ++ X] ⊢ ok)
    {qsI : List (U32 × RawTerm)} {cI : List U32}
    {ΔI : Metalean.Ctx L.ζ L.ps.length (0 + c1.length) (0 + c1.length + cI.length)}
    (hI : BindRawDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup
      (extendFreeStack (k := 0) (fun _ => none) c1) List.nil (varTele Γ1) qsI cI ΔI (varTele (Γ1 ++ ΔI)))
    (hokI : L.E[Γ1 ++ ΔI] ⊢ ok) (hmb : ∀ q ∈ qsI, q.2.maxBound = 0) (hfr : ∀ q ∈ qsI, q.1 ∉ S3 ++ c1)
    (hnd : (S3 ++ c1).Nodup) :
    ∃ Δ4 : Metalean.Ctx L.ζ L.ps.length (0 + (S3 ++ c1).length) (0 + (cI ++ (S3 ++ c1)).length),
      BindRawDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (k := 0) (fun _ => none) (S3 ++ c1)
        (varTele (Γ1 ++ X)) qsI (cI ++ (S3 ++ c1)) Δ4 (varTele ((Γ1 ++ X) ++ Δ4)) ∧
      (Γ1 ++ X) ++ Δ4 = ctxRecast rfl (by simp; omega)
        ((Γ1 ++ X) ++ Ctx.substN (fun v : Var (0 + c1.length) => (Expr.var ⟨v.val, by have := Tele.le X; omega⟩ :
          Expr L.ζ L.ps.length (0 + (S3 ++ c1).length))) cI.length ΔI) := by
  have hφ : ∀ fv v, extendFreeStack (k := 0) (fun _ => none) c1 fv = some v →
      extendFreeStack (k := 0) (fun _ => none) (S3 ++ c1) fv = some ⟨v.val, by have := Tele.le X; omega⟩ := by
    intro fv v hv
    have hfc : fv ∈ c1 := mem_of_extendFreeStack_none hv
    have hfS : fv ∉ S3 := fun hm => (List.nodup_append.mp hnd).2.2 fv hm fv hfc rfl
    rw [extendFreeStack_append_lift _ S3 c1 hfS, hv]
    rfl
  obtain ⟨Δw, hw⟩ := bindRaw_weaken_mid (X := X) hΓX hφ qsI List.nil cI .nil ΔI (varTele (Γ1 ++ ΔI)) hI
    hokI List.nodup_nil hmb (fun q hq => by
      rw [extendFreeStack_not_mem _ _ _ (hfr q hq)]; rfl)
  obtain ⟨Δ4, hb, heq⟩ := BindRawDenotes.rebase (L := L) (k := 0) (φ₀ := fun _ => none) (S3 ++ c1) qsI List.nil cI
    ((Γ1 ++ X) ++ Ctx.substN (fun v : Var (0 + c1.length) => (Expr.var ⟨v.val, by have := Tele.le X; omega⟩ :
          Expr L.ζ L.ps.length (0 + (S3 ++ c1).length))) 0 .nil) Δw _ (by simp) (by simp; omega) hw
    (fun q hq => hfr q hq) (fun _ h => by cases h)
  have hx := eq_of_heq (BindRawDenotes.xi_eq _ _ _ _ _ _ hw)
  have hx' := congrArg LocalContext.toCtx hx
  rw [varTele_toCtx, varTele_toCtx, Tele.nil_append] at hx'
  refine ⟨Δ4, ?_, ?_⟩
  · rw [heq] at hb
    exact hb
  · rw [hx']
    exact heq.symm


/-- Binder lists over consecutive stacks concatenate. -/
theorem BindRawDenotes.append {L : LogicalWorld} {k : Nat} {φ₀ : U32 → Option (Var k)} :
    ∀ (xs ys : List (U32 × RawTerm)) (clos c' clos'' : List U32)
      (Γ : Metalean.Ctx L.ζ L.ps.length 0 (k + clos.length))
      (Δ1 : Metalean.Ctx L.ζ L.ps.length (k + clos.length) (k + c'.length))
      (Δ2 : Metalean.Ctx L.ζ L.ps.length (k + c'.length) (k + clos''.length)) {m' m'' : Nat}
      (Ξ1 : Leap.EndStatement.LocalContext L.ζ L.ps.length (k + c'.length) m') (Ξ'' : Leap.EndStatement.LocalContext L.ζ L.ps.length (k + clos''.length) m''),
      BindRawDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup φ₀ clos (varTele Γ) xs c' Δ1 Ξ1 →
      BindRawDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup φ₀ c' (varTele (Γ ++ Δ1)) ys clos'' Δ2 Ξ'' →
      BindRawDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup φ₀ clos (varTele Γ) (xs ++ ys) clos''
        (Δ1 ++ Δ2) Ξ''
  | [], ys, clos, c', clos'', Γ, Δ1, Δ2, _, _, Ξ1, Ξ'', h1, h2 => by
    cases h1
    rw [Tele.nil_append]
    exact h2
  | (xi, rT) :: rest, ys, clos, c', clos'', Γ, Δ1, Δ2, _, _, Ξ1, Ξ'', h1, h2 => by
    cases h1 with
    | @cons _ _ _ _ _ _ ty A _ _ Δ_rest _ hf hn hR hD hP hRest =>
    have hassoc : Γ ++ ((Tele.nil.snoc A) ++ Δ_rest) = (Γ.snoc A) ++ Δ_rest := by
      rw [← Tele.append_assoc]; rfl
    rw [hassoc] at h2
    have ih := BindRawDenotes.append rest ys (xi :: clos) c' clos'' (Γ.snoc A) Δ_rest Δ2 Ξ1 Ξ'' hRest h2
    rw [Tele.append_assoc]
    exact .cons hf hn hR hD hP ih


/-- A binder in the middle of a binder list reads over the binders before it. -/
theorem BindRawDenotes.mid {L : LogicalWorld} {k : Nat} {φ₀ : U32 → Option (Var k)} (q : U32 × RawTerm)
    (ys : List (U32 × RawTerm)) :
    ∀ (xs : List (U32 × RawTerm)) (clos clos' : List U32) (Γ : Metalean.Ctx L.ζ L.ps.length 0 (k + clos.length))
      (Δ : Metalean.Ctx L.ζ L.ps.length (k + clos.length) (k + clos'.length)) {m' : Nat}
      (Ξ' : Leap.EndStatement.LocalContext L.ζ L.ps.length (k + clos'.length) m'),
      BindRawDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup φ₀ clos (varTele Γ) (xs ++ q :: ys) clos' Δ Ξ' →
      ∃ (cA : List U32) (ΔA : Metalean.Ctx L.ζ L.ps.length (k + clos.length) (k + cA.length)) (ty : U32)
        (A : Expr L.ζ L.ps.length (k + cA.length))
        (ΔB : Metalean.Ctx L.ζ L.ps.length (k + cA.length + 1) (k + clos'.length)),
        cA = (xs.map (·.1)).reverse ++ clos ∧
        BindRawDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup φ₀ clos (varTele Γ) xs cA ΔA
          (varTele (Γ ++ ΔA)) ∧
        φ₀ q.1 = none ∧ q.1 ∉ cA ∧ RawTermDenotes L.nodes ty q.2 ∧
        ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (varTele (Γ ++ ΔA)) (extendFreeStack φ₀ cA)
          ty A ∧ ExprProjTeleOK L.E L.B L.nodes ty A ∧
        BindRawDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup φ₀ (q.1 :: cA) (varTele ((Γ ++ ΔA).snoc A))
          ys clos' ΔB Ξ' ∧
        Δ = Tele.append ΔA (Tele.append (Tele.nil.snoc A) ΔB)
  | [], clos, clos', Γ, Δ, _, Ξ', h => by
    cases h with
    | @cons _ _ _ _ _ _ ty A _ _ Δ_rest _ hf hn hR hD hP hRest =>
    exact ⟨clos, .nil, ty, A, Δ_rest, by simp, .nil, hf, hn, hR, hD, hP, hRest, (Tele.nil_append _).symm⟩
  | (xi, rT) :: rest, clos, clos', Γ, Δ, _, Ξ', h => by
    cases h with
    | @cons _ _ _ _ _ _ ty0 A0 _ _ Δ_rest _ hf hn hR hD hP hRest =>
    obtain ⟨cA, ΔA, ty, A, ΔB, hcA, hA, hq1, hq2, hq3, hq4, hq5, hB, hΔ⟩ :=
      BindRawDenotes.mid q ys rest (xi :: clos) clos' (Γ.snoc A0) Δ_rest Ξ' hRest
    have hassoc : Γ.snoc A0 ++ ΔA = Γ ++ Tele.append (Tele.nil.snoc A0) ΔA :=
      Tele.append_assoc Γ (Tele.nil.snoc A0) ΔA
    refine ⟨cA, Tele.append (Tele.nil.snoc A0) ΔA, ty, A, ΔB, by rw [hcA]; simp, ?_, hq1, hq2, hq3, ?_, hq5, ?_, ?_⟩
    · rw [← hassoc]
      exact .cons hf hn hR hD hP hA
    · rw [← hassoc]; exact hq4
    · rw [← hassoc]; exact hB
    · rw [hΔ]
      exact (Tele.append_assoc (Tele.nil.snoc A0) ΔA (Tele.append (Tele.nil.snoc A) ΔB)).symm


end Layered.Check
