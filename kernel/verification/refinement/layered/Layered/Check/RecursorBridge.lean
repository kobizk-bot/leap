import Layered.Check.CtorRecFields
import Layered.Check.SuppliedRecs
import Layered.Check.RecursorSpec

/-!
# Recursor Rows Read After Admission

A block's recursor rows are generated after its formers and constructors, over the recursor's universe
parameters: the block's parameters with, unless the block eliminates only into `Prop`, the elimination level
in front. This module reads the generated rows in the world extended by the admitted inductive.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Metalean CategoryTheory
open Metalean.Checker.Value
open Leap.EndStatement
  (Occurrence RoleCoord IndBlockDecor BindingTable LocalContext ExprDenotes liftFree
    denoteCoord litC litN litL litS fixedSpellings arenaCell UnivDenotes)
open Leap.Refinement.Fixpoint Leap.Refinement.Terms Leap.Refinement.Levels
open Layered.Terms Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound
open Leap.SessionTheory (CtxEquiv ctxEquiv_refl ctxEquiv_symm ctxEquiv_trans typeEq_ctxEquiv_toLeft)

namespace Layered.Check

/-- A reading over the universe parameters `ps` reads over `n :: ps` with every parameter shifted past the new
front one. -/
theorem exprDenotes_levelShift {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ}
    {pre : Metalean.Checker.Value.punitEnv.as ⟶ E.as} {B : BindingTable E pre}
    {nodes : Nat → Option expr_ast.Node} {levels : Nat → Option level_ast.Univ}
    {ps : List U32} {n0 : U32} (hnd : ps.Nodup) (hnd' : (n0 :: ps).Nodup)
    {k m : Nat} {Ξ : Leap.EndStatement.LocalContext ζ ps.length k m} {φ : U32 → Option (Var k)} {h : U32} {e : Expr ζ ps.length k}
    {raw : RawTerm} (hd : ExprDenotes E K B nodes levels ps hnd Ξ φ h e) (hr : RawTermDenotes nodes h raw)
    (hok : raw.LevelsOK (fun l => ∃ u, UnivDenotes levels ps hnd l u)) :
    ExprDenotes E K B nodes levels (n0 :: ps) hnd'
      (Ξ.instL (fun j : Param ps.length => Level.param j.succ)) φ h
      (e{fun j : Param ps.length => (Level.param j.succ : Level (n0 :: ps).length)}) := by
  have hshift : ∀ i : Fin ps.length, ∃ j : Fin (n0 :: ps).length, (n0 :: ps)[j] = ps[i] ∧
      (Level.param i.succ : Level (n0 :: ps).length) = Level.param j :=
    fun i => ⟨i.succ, by simp, rfl⟩
  have hup : ∀ l, (∃ u, UnivDenotes levels ps hnd l u) → ∃ u, UnivDenotes levels (n0 :: ps) hnd' l u := by
    rintro l ⟨_, r, hr', rfl⟩
    obtain ⟨r', hr'', _⟩ := rawUnivDenotes_rename (hqs := hnd') hshift hr'
    exact ⟨_, r', hr'', rfl⟩
  refine exprDenotes_rename (hnd₁ := hnd') (fun j => Level.param j.succ) (R := Eq) ?_ hd h raw raw hr hr
    (RawLvlMap.refl_of (fun _ _ => rfl) raw hok) (Layered.Terms.RawTerm.LevelsOK.mono hup raw hok)
  rintro l₁ l₂ u₂ rfl ⟨r, hr', rfl⟩ _
  obtain ⟨r', hr'', he⟩ := rawUnivDenotes_rename (hqs := hnd') hshift hr'
  exact ⟨r', hr'', he.symm⟩


/-- Instantiating the outermost loose index after a block of closed arguments extends the block. -/
theorem substBlock_substOne_closed {vs : List RawTerm} {v : RawTerm} (hvs : ∀ x ∈ vs, x.maxBound = 0)
    (hv : v.maxBound = 0) : ∀ (r : RawTerm) (d : Nat),
    (r.substBlock vs (d + 1)).substBlock [v] d = r.substBlock (vs ++ [v]) d
  | .bound i, d => by
    have hcl : ∀ (x : RawTerm) (c a : Nat), x.maxBound = 0 → x.shift c a = x := fun x c a hx =>
      RawTerm.shift_of_maxBound_le (by omega)
    rcases Nat.lt_trichotomy i d with hlt | rfl | hgt
    · simp [RawTerm.substBlock, hlt, Nat.lt_succ_of_lt hlt]
    · simp [RawTerm.substBlock, hcl v 0 i hv]
    · by_cases hr : i - (d + 1) < vs.length
      · have hx := hvs _ (List.getElem_mem (show vs.length - 1 - (i - (d + 1)) < vs.length by omega))
        have hne : ¬ i < d + 1 := by omega
        simp only [RawTerm.substBlock, hne, ↓reduceIte, hr, ↓reduceDIte, hcl _ 0 (d + 1) hx]
        rw [RawTerm.substBlock_of_maxBound_le (by omega)]
        have hr' : i - d < (vs ++ [v]).length := by simp; omega
        simp only [show ¬ i < d by omega, ↓reduceIte, hr', ↓reduceDIte]
        rw [List.getElem_append_left (by simp; omega), hcl _ 0 d (hvs _ (List.getElem_mem _))]
        congr 1
        simp only [List.length_append, List.length_singleton]
        omega
      · simp only [RawTerm.substBlock, show ¬ i < d + 1 by omega, show ¬ i < d by omega, ↓reduceIte, hr,
          ↓reduceDIte, List.length_append, List.length_singleton]
        split_ifs
        all_goals first | omega | congr 1
  | .free _, _ | .sort _, _ | .const _ _, _ | .natLit _, _ | .strLit _, _ => rfl
  | .app f a, d => by
    simp only [RawTerm.substBlock, substBlock_substOne_closed hvs hv f d, substBlock_substOne_closed hvs hv a d]
  | .lam t b, d => by
    simp only [RawTerm.substBlock, substBlock_substOne_closed hvs hv t d, substBlock_substOne_closed hvs hv b (d + 1)]
  | .pi t b, d => by
    simp only [RawTerm.substBlock, substBlock_substOne_closed hvs hv t d, substBlock_substOne_closed hvs hv b (d + 1)]
  | .letE t v' b, d => by
    simp only [RawTerm.substBlock, substBlock_substOne_closed hvs hv t d, substBlock_substOne_closed hvs hv v' d,
      substBlock_substOne_closed hvs hv b (d + 1)]
  | .proj n i s, d => by
    simp only [RawTerm.substBlock, substBlock_substOne_closed hvs hv s d]

theorem substBlock_frees_append (R : RawTerm) (pre : List (U32 × RawTerm)) (q : U32 × RawTerm) (d : Nat) :
    (R.substBlock (pre.map fun q => RawTerm.free q.1) (d + 1)).substBlock [.free q.1] d =
      R.substBlock ((pre ++ [q]).map fun q => RawTerm.free q.1) d := by
  rw [substBlock_substOne_closed (fun x hx => by obtain ⟨p, -, rfl⟩ := List.mem_map.mp hx; rfl) rfl R d]
  simp

/-- On a literal Π chain `R` instantiated at the locals `pre`, a `PiPeel` walk is syntactic: each step's Π node
is the current term, each local's type strips the gadget annotations off the chain's next domain instantiated
at the locals before it, and the walk ends at the chain's tail instantiated at all of them. -/
theorem PiPeel.literal {W : World} {T : LocalTable} {Δ : Ctx} {nodes : Nat → Option expr_ast.Node}
    {gs : Option inductive.Gadgets} {e e' : U32} {qs : List (U32 × RawTerm)}
    (h : PiPeel W T Δ nodes gs e qs e') :
    ∀ (R : RawTerm) (pre : List (U32 × RawTerm)),
      RawTermDenotes nodes e (R.substBlock (pre.map fun q => RawTerm.free q.1) 0) →
      (∀ k < qs.length, ∃ a b, rawPiPeel R k = some (.pi a b)) →
      (∀ (k : Nat) (hk : k < qs.length) (ra rb : RawTerm), rawPiPeel R k = some (.pi ra rb) →
        ∃ g, gs = some g ∧ Unannotates g.unary.val g.binary.val
          (ra.substBlock ((pre ++ qs.take k).map fun q => RawTerm.free q.1) 0) (qs[k]'hk).2) ∧
      ∃ R', rawPiPeel R qs.length = some R' ∧
        RawTermDenotes nodes e' (R'.substBlock ((pre ++ qs).map fun q => RawTerm.free q.1) 0) := by
  induction h with
  | nil =>
    intro R pre he _
    exact ⟨fun _ hk => absurd hk (by simp), R, by simp [rawPiPeel], by simpa using he⟩
  | @cons e w a b e1 e' ra rb q qs hw hc hra hun hrb he1 _ ih =>
    intro R pre he hlit
    obtain ⟨ra0, rb0, hR⟩ := hlit 0 (by simp)
    simp only [rawPiPeel, Option.some.injEq] at hR
    subst hR
    have hpi : RawTermDenotes nodes e (.pi (ra0.substBlock (pre.map fun q => RawTerm.free q.1) 0)
        (rb0.substBlock (pre.map fun q => RawTerm.free q.1) 1)) := by simpa [RawTerm.substBlock] using he
    cases hpi with
    | pi hc' hda hdb =>
      have hwe : w = e := by
        rcases hw with h | ⟨-, ⟨n, hn, hnp⟩, -⟩
        · exact h
        · rw [hc'] at hn; cases hn; exact absurd rfl (hnp _ _)
      subst hwe
      rw [hc'] at hc
      cases hc
      have hraEq := RawTermDenotes.functional hra hda
      have hrbEq := RawTermDenotes.functional hrb hdb
      subst hraEq hrbEq
      have he1' : RawTermDenotes nodes e1 (rb0.substBlock ((pre ++ [q]).map fun q => RawTerm.free q.1) 0) := by
        rw [← substBlock_frees_append]; exact he1
      obtain ⟨hdom, R', hR', hfin⟩ := ih rb0 (pre ++ [q]) he1'
        (fun k hk => by simpa [rawPiPeel] using hlit (k + 1) (by simp; omega))
      refine ⟨fun k hk ra rb hk' => ?_, R', by simpa [rawPiPeel] using hR', by simpa using hfin⟩
      cases k with
      | zero =>
        simp only [rawPiPeel, Option.some.injEq, RawTerm.pi.injEq] at hk'
        obtain ⟨rfl, rfl⟩ := hk'
        simpa using hun
      | succ k =>
        obtain ⟨g, hg, hU⟩ := hdom k (by simp at hk; omega) ra rb (by simpa [rawPiPeel] using hk')
        exact ⟨g, hg, by simpa using hU⟩


theorem liftFreeN_none' {n : Nat} (d : Nat) :
    liftFreeN (n := n) d (fun _ => none) = fun _ => none := by
  funext fv
  rw [liftFreeN_apply]
  rfl

private theorem liftFree_none {n : Nat} : liftFree (fun _ : U32 => (none : Option (Var n))) = fun _ => none := by
  funext fv; simp [liftFree]

/-- **Reading a phase-4 Π walk.** A `PiPeel` walk over a literal Π chain, whose form with the walk's locals
closed reads as `t` over `Γ` (the base locals read through `φ₀`), opens locals whose types read, over the locals
before them, as a telescope `Δ` extending `Γ` (`BindRawDenotes`): each local's type is its binder's domain with the
gadget annotations the checker's sound gadgets strip, and the telescope's Π type over the remaining chain is
convertible to `Γ.pi t`. -/
theorem piPeel_read {L : LogicalWorld} {W : World} {T : LocalTable} {Δ₀ : Ctx} {gs : Option inductive.Gadgets}
    (hG : ∀ g, gs = some g → GadgetsSound L g.unary.val g.binary.val)
    {k : Nat} {φ₀ : U32 → Option (Var k)}
    {e e' : U32} {qs : List (U32 × RawTerm)} (hpeel : PiPeel W T Δ₀ L.nodes gs e qs e') :
    ∀ (pre : List (U32 × RawTerm)) (clos : List U32) (Γ : Metalean.Ctx L.ζ L.ps.length 0 (k + clos.length))
      (c : U32) (R : RawTerm) (t : Expr L.ζ L.ps.length (k + clos.length)),
      clos = (pre.map (·.1)).reverse →
      (pre ++ qs).Pairwise (fun a b => a.1.val < b.1.val) →
      (∀ q ∈ pre ++ qs, φ₀ q.1 = none) →
      (∀ q ∈ qs, ∃ a, RawTermDenotes L.nodes a q.2) →
      L.E[Γ] ⊢ ok → L.E[Γ] ⊢ t typ →
      RawTermDenotes L.nodes c R → R.maxBound ≤ pre.length →
      RawTermDenotes L.nodes e (R.substBlock (pre.map fun q => RawTerm.free q.1) 0) →
      ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (varTele Γ) (liftFreeN clos.length φ₀) c t →
      ExprProjTeleOK L.E L.B L.nodes c t →
      (∀ j < qs.length, ∃ a b, rawPiPeel R j = some (.pi a b)) →
      ∃ (clos' : List U32) (Δ : Metalean.Ctx L.ζ L.ps.length (k + clos.length) (k + clos'.length))
        (t' : Expr L.ζ L.ps.length (k + clos'.length)),
        clos' = ((pre ++ qs).map (·.1)).reverse ∧
        BindRawDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup φ₀ clos (varTele Γ) qs clos'
          Δ (varTele (Γ ++ Δ)) ∧
        (L.E[Γ ++ Δ] ⊢ ok) ∧ (L.E[.nil] ⊢ (Γ ++ Δ).pi t' ≡ Γ.pi t typ) ∧ ∀ q ∈ qs, q.2.maxBound = 0 := by
  induction hpeel with
  | nil =>
    intro pre clos Γ c R t hclos _ _ _ hΓ ht _ _ _ _ _ _
    exact ⟨clos, .nil, t, by simp [hclos], .nil, hΓ,
      ctxEquiv_pi_typeEq L.hE hΓ (ctxEquiv_refl hΓ) (IsType.typeEq ht), fun _ h => by cases h⟩
  | @cons e w a b e1 e' ra rb q qs hw hc hra hun hrb he1 _ ih =>
    intro pre clos Γ c R t hclos hpw hfr hloc hΓ ht hcR hmb he hd hpt hlit
    obtain ⟨ra0, rb0, hR⟩ := hlit 0 (by simp)
    simp only [rawPiPeel, Option.some.injEq] at hR
    subst hR
    have hpi : RawTermDenotes L.nodes e (.pi (ra0.substBlock (pre.map fun q => RawTerm.free q.1) 0)
        (rb0.substBlock (pre.map fun q => RawTerm.free q.1) 1)) := by simpa [RawTerm.substBlock] using he
    cases hpi with
    | pi hce hda hdb =>
    have hwe : w = e := by
      rcases hw with h | ⟨-, ⟨n, hn, hnp⟩, -⟩
      · exact h
      · rw [hce] at hn; cases hn; exact absurd rfl (hnp _ _)
    subst hwe
    rw [hce] at hc
    cases hc
    have hraEq := RawTermDenotes.functional hra hda
    have hrbEq := RawTermDenotes.functional hrb hdb
    subst hraEq hrbEq
    cases hcR with
    | @pi _ ca cb _ _ hcc hca hcb =>
    obtain ⟨d', b', rfl, hdd, hdb'⟩ := exprDenotes_pi_inv hcc hd
    obtain ⟨hpd, hpb⟩ := exprProjTeleOK_pi_inv hcc hpt
    obtain ⟨u0, ht0⟩ := ht
    obtain ⟨⟨u, hdT⟩, hbT⟩ := DefeqR.forallE_inv ht0
    -- the domain, read with the locals opened so far
    have hnd : (pre.map (·.1)).Nodup :=
      List.pairwise_map.mpr ((List.pairwise_append.mp hpw).1.imp fun h he => by rw [he] at h; exact Nat.lt_irrefl _ h)
    subst hclos
    obtain ⟨hdA0, hpA⟩ := exprDenotes_openFree_aux φ₀ (pre.map (·.1))
      (fun x hx => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
        exact hfr p (List.mem_append_left _ hp)) hnd hdd hpd 0
      (by simp) (fun fv => by simp only [liftFreeN_apply, Option.map_map]; rfl) hca
      (by simp only [RawTerm.maxBound] at hmb; simp; omega)
      (by rw [List.map_map]; exact hda)
    have hdA : ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (varTele Γ)
        (extendFreeStack φ₀ (pre.map (·.1)).reverse) a d' := by
      convert hdA0 using 1
      funext fv
      simp only [liftFreeN]
      cases extendFreeStack φ₀ (pre.map (·.1)).reverse fv <;> rfl
    -- the local's type strips the domain's gadget annotations
    obtain ⟨a1, ha1⟩ := hloc q List.mem_cons_self
    obtain ⟨g, hg, hU⟩ := hun
    obtain ⟨A', hA', hpA', hdefA⟩ := unannotates_defeq (hG g hg) hΓ (Ξ := varTele Γ) (sub := Subst.id) hU hda ha1
      hdA hpA (by rw [Expr.subst_id]; exact hdT)
    rw [Expr.subst_id, Expr.subst_id] at hdefA
    have hDA : L.E[Γ] ⊢ d' ≡ A' typ := TypeEq.ofDefEq hdefA
    have hAT : L.E[Γ] ⊢ A' typ := hDA.right
    have hΓ' : L.E[Γ.snoc A'] ⊢ ok := .snoc hΓ hAT
    have hbA : L.E[Γ.snoc A'] ⊢ b' typ := by
      obtain ⟨u₂, hb⟩ := hbT
      exact ⟨u₂, Defeq.snocConvTy hDA hb⟩
    have hdb'' : ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (varTele (Γ.snoc A'))
        (liftFreeN (q.1 :: (pre.map (·.1)).reverse).length φ₀) cb b' := by
      refine exprDenotes_snocVar_conv (u := u) ?_ hdb'
      rw [varTele_toCtx, varTele_letSubst, Expr.subst_id, Expr.subst_id]
      exact hdefA
    have hnot : q.1 ∉ (pre.map (·.1)).reverse := by
      intro hm
      obtain ⟨p, hp, hpq⟩ := List.mem_map.mp (List.mem_reverse.mp hm)
      have hlt := (List.pairwise_append.mp hpw).2.2 p hp q List.mem_cons_self
      rw [hpq] at hlt
      exact Nat.lt_irrefl _ hlt
    obtain ⟨clos', Δr, t', hclos', hbind, hok, hEq, hmbR⟩ := ih (pre ++ [q]) (q.1 :: (pre.map (·.1)).reverse) (Γ.snoc A') cb rb0 b'
      (by simp) (by simpa using hpw) (fun q' hq' => hfr q' (by simpa using hq'))
      (fun q' hq' => hloc q' (List.mem_cons_of_mem _ hq')) hΓ' hbA hcb
      (by simp only [RawTerm.maxBound] at hmb; simp; omega) (by rw [← substBlock_frees_append]; exact he1) hdb'' hpb
      (fun k hk => by simpa [rawPiPeel] using hlit (k + 1) (by simp; omega))
    have hassoc : Γ ++ ((Tele.nil.snoc A') ++ Δr) = (Γ.snoc A') ++ Δr := by
      rw [← Tele.append_assoc]; rfl
    have hmbq : q.2.maxBound = 0 := by
      have h1 := maxBound_substBlock_free (pre.map (·.1)) ra0 0 (by simp only [RawTerm.maxBound] at hmb; simp; omega)
      rw [List.map_map] at h1
      have h2 := unannotates_maxBound_le hU
      change (ra0.substBlock (pre.map fun q => RawTerm.free q.1) 0).maxBound ≤ 0 at h1
      omega
    refine ⟨clos', (Tele.nil.snoc A') ++ Δr, t', by rw [hclos']; simp, ?_, by rw [hassoc]; exact hok, ?_,
      fun q' hq' => ?_⟩
    · rw [hassoc]
      exact .cons (hfr q (by simp)) hnot ha1 hA' hpA' hbind
    · rw [hassoc]
      exact hEq.trans (ctxEquiv_pi_typeEq L.hE hΓ (ctxEquiv_refl hΓ)
        (TypeEq.forallE_congr' L.hE hΓ hDA.symm (IsType.typeEq hbA)))
    · rcases List.mem_cons.mp hq' with rfl | hq'
      · exact hmbq
      · exact hmbR q' hq'


/-- Π types over telescopes of the same length are convertible only binder by binder: the telescopes are
entrywise convertible and so are the bodies. -/
theorem ctx_pi_inj {ζ : Sigs} {E : Env ζ} (hE : EnvWF E) {ℓ : Nat} :
    ∀ {m : Nat} {Γ P : Metalean.Ctx ζ ℓ 0 m} {t B : Expr ζ ℓ m},
      E[Γ] ⊢ ok → E[.nil] ⊢ Γ.pi t ≡ P.pi B typ → CtxEquiv E Γ P ∧ E[Γ] ⊢ t ≡ B typ
  | 0, .nil, .nil, _, _, _, h => ⟨.nil, h⟩
  | _ + 1, .snoc _ _, .snoc _ _, _, _, hΓ, h => by
    cases hΓ with
    | snoc hΓ0 _ =>
      obtain ⟨hctx, hfa⟩ := ctx_pi_inj hE hΓ0 h
      obtain ⟨hAC, htB⟩ := TypeEq.forallE_inj hE hΓ0 hfa
      exact ⟨.snoc hctx hAC, htB⟩


/-- On a literal Π chain `R` instantiated at the locals `pre`, an `InstPis` walk is syntactic: it ends at the
chain's tail instantiated at `pre` and the instantiating locals. -/
theorem InstPis.literal {W : World} {T : LocalTable} {Δ : Ctx} {nodes : Nat → Option expr_ast.Node}
    {e e' : U32} {qs : List (U32 × RawTerm)} (h : InstPis W T Δ nodes e qs e') :
    ∀ (R : RawTerm) (pre : List (U32 × RawTerm)),
      RawTermDenotes nodes e (R.substBlock (pre.map fun q => RawTerm.free q.1) 0) →
      (∀ k < qs.length, ∃ a b, rawPiPeel R k = some (.pi a b)) →
      ∃ R', rawPiPeel R qs.length = some R' ∧
        RawTermDenotes nodes e' (R'.substBlock ((pre ++ qs).map fun q => RawTerm.free q.1) 0) := by
  induction h with
  | nil =>
    intro R pre he _
    exact ⟨R, by simp [rawPiPeel], by simpa using he⟩
  | @cons e w a b e1 e' rb q qs hw hc hrb he1 _ ih =>
    intro R pre he hlit
    obtain ⟨ra0, rb0, hR⟩ := hlit 0 (by simp)
    simp only [rawPiPeel, Option.some.injEq] at hR
    subst hR
    have hpi : RawTermDenotes nodes e (.pi (ra0.substBlock (pre.map fun q => RawTerm.free q.1) 0)
        (rb0.substBlock (pre.map fun q => RawTerm.free q.1) 1)) := by simpa [RawTerm.substBlock] using he
    cases hpi with
    | pi hce _ hdb =>
    have hwe : w = e := by
      rcases hw with h | ⟨-, ⟨n, hn, hnp⟩, -⟩
      · exact h
      · rw [hce] at hn; cases hn; exact absurd rfl (hnp _ _)
    subst hwe
    rw [hce] at hc
    cases hc
    have hrbEq := RawTermDenotes.functional hrb hdb
    subst hrbEq
    obtain ⟨R', hR', hfin⟩ := ih rb0 (pre ++ [q]) (by rw [← substBlock_frees_append]; exact he1)
      (fun k hk => by simpa [rawPiPeel] using hlit (k + 1) (by simp; omega))
    exact ⟨R', by simpa [rawPiPeel] using hR', by simpa using hfin⟩

/-- The reading of a literal Π chain over `Γ` peels `k` binders: the chain's `k`-th tail reads over `Γ`
extended by the peeled domains' readings, under the same Π type. -/
theorem exprDenotes_peel {L : LogicalWorld} {n : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (c : U32)
    (R : RawTerm) (t : Expr L.ζ L.ps.length n) (hR : RawTermDenotes L.nodes c R)
    (hd : ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (varTele Γ) (fun _ => none) c t)
    (hpt : ExprProjTeleOK L.E L.B L.nodes c t) :
    ∀ (k : Nat), (∀ j < k, ∃ a b, rawPiPeel R j = some (.pi a b)) →
      ∃ (Δ : Metalean.Ctx L.ζ L.ps.length n (n + k)) (c' : U32) (R' : RawTerm) (t' : Expr L.ζ L.ps.length (n + k)),
        rawPiPeel R k = some R' ∧ RawTermDenotes L.nodes c' R' ∧
        ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (varTele (Γ ++ Δ)) (fun _ => none) c' t' ∧
        ExprProjTeleOK L.E L.B L.nodes c' t' ∧ Γ.pi t = (Γ ++ Δ).pi t'
  | 0, _ => ⟨.nil, c, R, t, by simp [rawPiPeel], hR, hd, hpt, rfl⟩
  | k + 1, hlit => by
    obtain ⟨Δ, c', R', t', hR', hc', hd', hpt', heq⟩ := exprDenotes_peel Γ c R t hR hd hpt k
      (fun j hj => hlit j (by omega))
    obtain ⟨a, b, hab⟩ := hlit k (by omega)
    rw [hR'] at hab
    cases hab
    cases hc' with
    | @pi _ ca cb _ _ hcc hca hcb =>
    obtain ⟨d', b', rfl, -, hdb⟩ := exprDenotes_pi_inv hcc hd'
    obtain ⟨-, hpb⟩ := exprProjTeleOK_pi_inv hcc hpt'
    rw [liftFree_none] at hdb
    exact ⟨Δ.snoc d', cb, b, b', rawPiPeel_succ hR', hcb, hdb, hpb, heq⟩


/-- **A family's type past its parameters.** When a family's closed type, a literal Π chain over `k`
binders, is convertible to `P.pi B`, its `k`-th tail reads over any telescope `Γ` entrywise convertible to `P`
as an expression convertible to `B`. -/
theorem family_tail_read {L : LogicalWorld} {k m : Nat} (hm : 0 + k = m) {ty : U32} {R : RawTerm}
    {ty' : Expr L.ζ L.ps.length 0} {P Γ : Metalean.Ctx L.ζ L.ps.length 0 m} {B : Expr L.ζ L.ps.length m}
    (hR : RawTermDenotes L.nodes ty R)
    (hd : ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) ty ty')
    (hpt : ExprProjTeleOK L.E L.B L.nodes ty ty')
    (hlit : ∀ j < k, ∃ a b, rawPiPeel R j = some (.pi a b))
    (hEq : L.E[.nil] ⊢ ty' ≡ P.pi B typ) (hΓP : CtxEquiv L.E Γ P) :
    ∃ (c' : U32) (R' : RawTerm) (T : Expr L.ζ L.ps.length m),
      rawPiPeel R k = some R' ∧ RawTermDenotes L.nodes c' R' ∧
      ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (varTele Γ) (fun _ => none) c' T ∧
      ExprProjTeleOK L.E L.B L.nodes c' T ∧ (L.E[Γ] ⊢ T ≡ B typ) := by
  subst hm
  obtain ⟨Δ, c', R', t', hR', hc', hd', hpt', heq⟩ := exprDenotes_peel .nil ty R ty' hR hd hpt k hlit
  rw [Tele.nil_append] at hd' heq
  have heq' : ty' = Δ.pi t' := heq
  obtain ⟨l, hl⟩ := hEq.left
  rw [heq'] at hl
  obtain ⟨hΔok, -⟩ := Ctx.pi_isType_inv (Γ := .nil) Δ .nil hl
  rw [Tele.nil_append] at hΔok
  obtain ⟨hΔP, htB⟩ := ctx_pi_inj L.hE hΔok (heq' ▸ hEq)
  have hΓΔ := ctxEquiv_trans hΓP (ctxEquiv_symm hΔP)
  obtain ⟨u, hu⟩ := htB.left
  refine ⟨c', R', t', hR', hc', ?_, hpt', typeEq_ctxEquiv_toLeft hΓΔ htB⟩
  refine exprDenotes_ctxEquiv_toLeft hd' (by rw [varTele_letSubst, varTele_letSubst])
    (by rw [varTele_toCtx, varTele_toCtx]; exact hΓΔ) (by rw [varTele_toCtx]; exact hΔok) ⟨.sort u, ?_⟩
  rw [varTele_toCtx, varTele_letSubst, Expr.subst_id]
  exact hu


/-- A head applied to free locals reads as the head's reading applied to the locals' variables. -/
theorem exprDenotes_freeSpine {ζ : Sigs} {E : Env ζ} {pre : punitEnv.as ⟶ E.as} {B : BindingTable E pre}
    {nodes : Nat → Option expr_ast.Node} {levels : Nat → Option level_ast.Univ} {ps : List U32}
    {hnodup : ps.Nodup} {n m : Nat} {Ξ : Leap.EndStatement.LocalContext ζ ps.length n m} {φ : U32 → Option (Var n)} :
    ∀ {xs : List U32} {vs : List (Var n)}, List.Forall₂ (fun x v => φ x = some v) xs vs →
    ∀ {h : RawTerm} {h' : Expr ζ ps.length n},
      (∀ hh, RawTermDenotes nodes hh h →
        ExprDenotes E .all B nodes levels ps hnodup Ξ φ hh h' ∧ ExprProjTeleOK E B nodes hh h') →
      ∀ e, RawTermDenotes nodes e ((xs.map RawTerm.free).foldl .app h) →
        ExprDenotes E .all B nodes levels ps hnodup Ξ φ e ((vs.map Expr.var).foldl .app h') ∧
        ExprProjTeleOK E B nodes e ((vs.map Expr.var).foldl .app h')
  | _, _, .nil, _, _, hhead, e, he => hhead e he
  | _, _, .cons hxv hrest, h, h', hhead, e, he =>
    exprDenotes_freeSpine hrest (h := .app h (.free _)) (h' := .app h' (.var _)) (fun hh hr => by
      cases hr with
      | app hc hf ha =>
        cases ha with
        | free hca =>
          obtain ⟨hdf, hpf⟩ := hhead _ hf
          exact ⟨.app hc hdf (.free hca hxv), .app hc hpf (.free hca)⟩) e he


/-- The arguments of a typed inductive family form a substitution into its argument telescope. -/
theorem ind_args_substWF {ζ : Sigs} {E : Env ζ} (hE : EnvWF E) {ℓ n : Nat} {Γ : Metalean.Ctx ζ ℓ 0 n}
    {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts} {ls : Fin ι.nlevels → Level ℓ}
    {ps : Fin ι.nparams → Expr ζ ℓ n} {is : Fin (ι.nindices s) → Expr ζ ℓ n} {t : Expr ζ ℓ n}
    (h : E[Γ] ⊢ .ind η s ls ps is : t) :
    E[Γ] ⊢ Fin.append ps is ⊣ ((E.get η).block.argTele s){ls} := by
  obtain ⟨ps₁, is₁, hps, his, -⟩ := DefeqR.ind_inv h
  have hB := hE.inductiveWF η
  have hps₂ : ∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p := fun p => hB.paramType_conv p hps
  have his₂ : ∀ i, E[Γ] ⊢ is i : (E.get η).block.indexType ls s ps is i := fun i => hB.indexType_conv i hps his
  unfold Inductive.argTele
  exact hB.indexSubstEq hps₂ his₂

/-- An inductive family's head applied to its arguments is convertible to the family at those arguments. -/
theorem indHead_apps_typeEq {ζ : Sigs} {E : Env ζ} (hE : EnvWF E) {ℓ n : Nat} {Γ : Metalean.Ctx ζ ℓ 0 n}
    (hΓ : E[Γ] ⊢ ok) {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts} {ls : Fin ι.nlevels → Level ℓ}
    {ps : Fin ι.nparams → Expr ζ ℓ n} {is : Fin (ι.nindices s) → Expr ζ ℓ n} {t : Expr ζ ℓ n}
    (h : E[Γ] ⊢ .ind η s ls ps is : t) :
    E[Γ] ⊢ (indHeadSpec E η s ls).term.wkClosed.apps (Fin.append ps is) ≡ .ind η s ls ps is typ := by
  obtain ⟨hTele, hBody⟩ := indHeadSpec_wf (η := η) (s := s) (ls := ls) hE
  have hxs := ind_args_substWF hE h
  have hsub : (indHeadSpec E η s ls).body.subst (Fin.append ps is) = .ind η s ls ps is := by
    have h1 : ∀ p : Fin ι.nparams, Fin.append ps is ⟨p.val, by omega⟩ = ps p := fun p => Fin.append_left ps is p
    have h2 : ∀ i : Fin (ι.nindices s), Fin.append ps is ⟨ι.nparams + i.val, by omega⟩ = is i :=
      fun i => Fin.append_right ps is i
    simp only [indHeadSpec, Expr.subst_ind, Expr.subst_var, h1, h2]
  obtain ⟨_, _, -, -, hsort⟩ := DefeqR.ind_inv h
  have hind := hsort.conv h
  have key : ∀ X : Expr ζ ℓ n, X = (indHeadSpec E η s ls).body.subst (Fin.append ps is) →
      E[Γ] ⊢ X : .sort ((E.get η).block.level{ls}) →
      E[Γ] ⊢ (indHeadSpec E η s ls).term.wkClosed.apps (Fin.append ps is) ≡ X typ := by
    rintro X rfl hX
    exact (TypeEq.ofDefEq (HeadSpec.body_defeq_apps _ hE hΓ hTele hBody hxs hX)).symm
  exact key _ hsub.symm hind


theorem rawPiPeel_add : ∀ (a b : Nat) (R R' : RawTerm), rawPiPeel R a = some R' → rawPiPeel R (a + b) = rawPiPeel R' b
  | 0, b, R, R', h => by
    simp only [rawPiPeel, Option.some.injEq] at h
    subst h
    simp
  | a + 1, b, R, R', h => by
    rw [show a + 1 + b = (a + b) + 1 by omega]
    cases R with
    | pi _ rb => simp only [rawPiPeel] at h ⊢; exact rawPiPeel_add a b rb R' h
    | _ => simp [rawPiPeel] at h

theorem rawPiPeel_substBlock (args : List RawTerm) :
    ∀ (j : Nat) (r r' : RawTerm) (d : Nat), rawPiPeel r j = some r' →
      rawPiPeel (r.substBlock args d) j = some (r'.substBlock args (d + j))
  | 0, r, r', d, h => by simp only [rawPiPeel, Option.some.injEq] at h; subst h; simp [rawPiPeel]
  | j + 1, r, r', d, h => by
    cases r with
    | pi _ rb =>
      simp only [rawPiPeel] at h
      simp only [RawTerm.substBlock, rawPiPeel]
      rw [rawPiPeel_substBlock args j rb r' (d + 1) h]
      congr 2
      omega
    | _ => simp [rawPiPeel] at h

/-- **A family's index locals.** A phase-4 motive walk instantiates a family's type, a literal Π chain over its
parameters and index binders, at the parameter locals `pqs`, then opens the index locals `qsI`. Over a parameter
telescope `Γ` entrywise convertible to the family's parameters `P`, reading the parameter locals as its variables,
the index locals bind as a telescope `Δ` extending `Γ` (`BindRawDenotes` from the parameters' stack), whose
Π type over the chain's tail is convertible to `Γ.pi T'` with `T'` convertible to `B`, where the family's type is
convertible to `P.pi B`. -/
theorem indices_read {L : LogicalWorld} {W : World} {T : LocalTable} {Δ₀ : Ctx} {gs : Option inductive.Gadgets}
    (hG : ∀ g, gs = some g → GadgetsSound L g.unary.val g.binary.val)
    {ty tyI eI : U32} {pqs qsI : List (U32 × RawTerm)} {R : RawTerm}
    {ty' : Expr L.ζ L.ps.length 0}
    {P Γ : Metalean.Ctx L.ζ L.ps.length 0 (0 + ((pqs.map (·.1)).reverse).length)}
    {B : Expr L.ζ L.ps.length (0 + ((pqs.map (·.1)).reverse).length)}
    (hinst : InstPis W T Δ₀ L.nodes ty pqs tyI) (hpeel : PiPeel W T Δ₀ L.nodes gs tyI qsI eI)
    (hR : RawTermDenotes L.nodes ty R)
    (hd : ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) ty ty')
    (hpt : ExprProjTeleOK L.E L.B L.nodes ty ty')
    (hlit : ∀ j < pqs.length + qsI.length, ∃ a b, rawPiPeel R j = some (.pi a b))
    (hEq : L.E[.nil] ⊢ ty' ≡ P.pi B typ) (hΓ : L.E[Γ] ⊢ ok) (hΓP : CtxEquiv L.E Γ P)
    (hpw : (pqs ++ qsI).Pairwise (fun a b => a.1.val < b.1.val))
    (hloc : ∀ q ∈ qsI, ∃ a, RawTermDenotes L.nodes a q.2) :
    ∃ (clos' : List U32)
      (Δ : Metalean.Ctx L.ζ L.ps.length (0 + ((pqs.map (·.1)).reverse).length)
        (0 + ((pqs.map (·.1)).reverse).length + clos'.length))
      (t' : Expr L.ζ L.ps.length (0 + ((pqs.map (·.1)).reverse).length + clos'.length))
      (T' : Expr L.ζ L.ps.length (0 + ((pqs.map (·.1)).reverse).length)),
      clos' = (qsI.map (·.1)).reverse ∧
      BindRawDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup
        (extendFreeStack (fun _ => none) (pqs.map (·.1)).reverse) List.nil (varTele Γ) qsI clos' Δ (varTele (Γ ++ Δ)) ∧
      (L.E[Γ ++ Δ] ⊢ ok) ∧ (L.E[.nil] ⊢ (Γ ++ Δ).pi t' ≡ Γ.pi T' typ) ∧ (L.E[Γ] ⊢ T' ≡ B typ) ∧
      ∀ q ∈ qsI, q.2.maxBound = 0 := by
  obtain ⟨c', R', T', hR', hc', hdT, hpT, hTB⟩ := family_tail_read (k := pqs.length) (by simp) hR hd hpt
    (fun j hj => hlit j (by omega)) hEq hΓP
  obtain ⟨R'', hR'', htyI⟩ := InstPis.literal hinst R ([] : List (U32 × RawTerm))
    (by rw [List.map_nil, RawTerm.substBlock_nil]; exact hR) (fun j hj => hlit j (by omega))
  rw [hR'] at hR''
  cases hR''
  have hnd : (pqs.map (·.1)).Nodup :=
    List.pairwise_map.mpr ((List.pairwise_append.mp hpw).1.imp fun h he => by rw [he] at h; exact Nat.lt_irrefl _ h)
  have hmb : R'.maxBound ≤ 0 + (pqs.map (·.1)).length := by
    have := exprDenotes_maxBound_le hdT hc'; simp at this ⊢; omega
  have htyI0 : RawTermDenotes L.nodes tyI (R'.substBlock (pqs.map fun q => RawTerm.free q.1) 0) := by
    simpa only [List.nil_append] using htyI
  have htyI' : RawTermDenotes L.nodes tyI (R'.substBlock ((pqs.map (·.1)).map RawTerm.free) 0) := by
    rw [List.map_map]; exact htyI0
  obtain ⟨hdI0, hpI⟩ := exprDenotes_openFree_aux (k := 0) (fun _ => none) (pqs.map (·.1)) (fun _ _ => rfl) hnd hdT
    hpT 0 (by simp) (fun fv => by simp [liftFreeN_none']) hc' hmb htyI'
  have hdI : ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (varTele Γ)
      (extendFreeStack (fun _ => none) (pqs.map (·.1)).reverse) tyI T' := by
    convert hdI0 using 1
    funext fv
    simp only [liftFreeN]
    cases extendFreeStack (fun _ => none) (pqs.map (·.1)).reverse fv <;> rfl
  have hfr : ∀ q ∈ ([] : List (U32 × RawTerm)) ++ qsI,
      extendFreeStack (k := 0) (fun _ => none) (pqs.map (·.1)).reverse q.1 = none := by
    intro q hq
    rw [extendFreeStack_not_mem _ _ _ (fun hm => by
      obtain ⟨p, hp, hpq⟩ := List.mem_map.mp (List.mem_reverse.mp hm)
      have hlt := (List.pairwise_append.mp hpw).2.2 p hp q (by simpa using hq)
      rw [hpq] at hlt
      exact Nat.lt_irrefl _ hlt)]
    rfl
  have hdI' : ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (varTele Γ)
      (liftFreeN (List.nil : List U32).length (extendFreeStack (k := 0) (fun _ => none) (pqs.map (·.1)).reverse))
      tyI T' := hdI
  obtain ⟨clos', Δ, t', hclos', hbind, hok, hpi, hmbq⟩ :=
    piPeel_read (k := 0 + ((pqs.map (·.1)).reverse).length) (φ₀ := extendFreeStack (k := 0) (fun _ => none) (pqs.map (·.1)).reverse)
      hG hpeel List.nil List.nil Γ tyI (R'.substBlock (pqs.map fun q => RawTerm.free q.1) 0) T' rfl
      (by simpa using (List.pairwise_append.mp hpw).2.1) hfr hloc hΓ hTB.left htyI0
      (by have := maxBound_substBlock_free (pqs.map (·.1)) R' 0 (by simpa using hmb); rw [List.map_map] at this; exact this)
      (by rw [List.map_nil, RawTerm.substBlock_nil]; exact htyI0) hdI' hpI
      (fun j hj => by
        obtain ⟨a, b, hab⟩ := hlit (pqs.length + j) (by omega)
        rw [rawPiPeel_add _ _ _ _ hR'] at hab
        exact ⟨_, _, rawPiPeel_substBlock _ j R' _ 0 hab⟩)
  exact ⟨clos', Δ, t', T', by simpa using hclos', hbind, hok, hpi, hTB, hmbq⟩


/-- The renaming that moves the variables past the first `n` to start at `N`, inserting `N - n` binders. -/
def midRen {n N : Nat} (h : n ≤ N) (k : Nat) : Ren (n + k) (N + k) :=
  fun v => if hv : v.val < n then ⟨v.val, by omega⟩ else ⟨v.val - n + N, by omega⟩

/-- **Weakening a reading in the middle.** A reading over `Γ ++ Δ` of a term without loose bound variables
reads, after inserting the binders `X` between `Γ` and `Δ`, as its renaming past `X`, under any free map that
sends the locals the reading maps to their renamed variables. -/
theorem exprDenotes_weaken_mid {L : LogicalWorld} {n N k : Nat} {Γ : Metalean.Ctx L.ζ L.ps.length 0 n}
    {X : Metalean.Ctx L.ζ L.ps.length n N} {Δ : Metalean.Ctx L.ζ L.ps.length n (n + k)}
    (hΓX : L.E[Γ ++ X] ⊢ ok) (hΔ : TeleWF L.E (fun _ => True) Γ Δ) (hΓΔ : L.E[Γ ++ Δ] ⊢ ok)
    {φ : U32 → Option (Var (n + k))} {e : U32} {t : Expr L.ζ L.ps.length (n + k)} {r : RawTerm}
    (hd : ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (varTele (Γ ++ Δ)) φ e t)
    (hp : ExprProjTeleOK L.E L.B L.nodes e t) (hr : RawTermDenotes L.nodes e r) (hmb : r.maxBound = 0)
    (hty : ∃ T, L.E[Γ ++ Δ] ⊢ t : T) {φ₂ : U32 → Option (Var (N + k))}
    (hφ : ∀ fv v, φ fv = some v → φ₂ fv = some (midRen (Tele.le X) k v)) :
    ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup
      (varTele ((Γ ++ X) ++ Ctx.substN (fun v : Var n => (Expr.var ⟨v.val, by have := Tele.le X; omega⟩ :
        Expr L.ζ L.ps.length N)) k Δ))
      φ₂ e (t.rename (midRen (Tele.le X) k)) ∧
    ExprProjTeleOK L.E L.B L.nodes e (t.rename (midRen (Tele.le X) k)) := by
  let σ0 : Subst L.ζ L.ps.length n N := fun v => .var ⟨v.val, by have := Tele.le X; omega⟩
  have hσ0 : L.E[Γ ++ X] ⊢ σ0 ⊣ Γ := substWF_append_weaken Γ X hΓX
  have hσ : L.E[(Γ ++ X) ++ Ctx.substN σ0 k Δ] ⊢ σ0.liftN k ⊣ Γ ++ Δ := SubstWF.liftN hΔ hσ0
  have hσeq : ∀ v, σ0.liftN k v = .var (midRen (Tele.le X) k v) := by
    intro v
    rw [subst_liftN_eq]
    unfold midRen
    split
    · rfl
    · congr 1
      apply Fin.ext
      simp only
      omega
  refine exprDenotes_rename_ctx hd hp _ _ (midRen (Tele.le X) k) (σ0.liftN k) 0 r hr (by omega) (Nat.zero_le _)
    (Nat.zero_le _) (fun i hi => absurd hi (Nat.not_lt_zero _)) hφ (fun v => ?_) ?_ ?_ ?_
  · rw [varTele_letSubst, varTele_letSubst, Expr.subst_id]
    exact (hσeq v).symm
  · rw [varTele_toCtx, varTele_toCtx]; exact hσ
  · rw [varTele_toCtx]; exact hΓΔ
  · rw [varTele_toCtx, varTele_letSubst, Expr.subst_id]; exact hty


theorem ctxWF_append_left {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Metalean.Ctx ζ ℓ 0 n} :
    ∀ {m : Nat} {Δ : Metalean.Ctx ζ ℓ n m}, E[Γ ++ Δ] ⊢ ok → E[Γ] ⊢ ok
  | _, .nil, h => h
  | _, .snoc _ _, h => by
    cases h with
    | snoc h0 _ => exact ctxWF_append_left h0

theorem teleWF_of_ok {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Metalean.Ctx ζ ℓ 0 n} :
    ∀ {m : Nat} {Δ : Metalean.Ctx ζ ℓ n m}, E[Γ ++ Δ] ⊢ ok → TeleWF E (fun _ => True) Γ Δ
  | _, .nil, _ => .nil
  | _, .snoc _ _, h => by
    cases h with
    | snoc h0 hA =>
      obtain ⟨u, hu⟩ := hA
      exact .snoc (teleWF_of_ok h0) ⟨u, trivial, hu⟩

/-- **Weakening a binder list in the middle.** A binder list read over `Γ` extended by `Δpre`, its stacked locals
`clos` read through `φP`, reads after inserting `X` between `Γ` and `Δpre` under any base map `φC` sending `φP`'s
locals to the same variables: each binder's type becomes its renaming past `X`. -/
theorem bindRaw_weaken_mid {L : LogicalWorld} {n N : Nat} {Γ : Metalean.Ctx L.ζ L.ps.length 0 n}
    {X : Metalean.Ctx L.ζ L.ps.length n N} (hΓX : L.E[Γ ++ X] ⊢ ok)
    {φP : U32 → Option (Var n)} {φC : U32 → Option (Var N)}
    (hφ : ∀ fv v, φP fv = some v → φC fv = some ⟨v.val, by have := Tele.le X; omega⟩) :
    ∀ (qs : List (U32 × RawTerm)) (clos clos' : List U32) (Δpre : Metalean.Ctx L.ζ L.ps.length n (n + clos.length))
      (Δ : Metalean.Ctx L.ζ L.ps.length (n + clos.length) (n + clos'.length)) {m' : Nat}
      (Ξ' : Leap.EndStatement.LocalContext L.ζ L.ps.length (n + clos'.length) m'),
      BindRawDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup φP clos (varTele (Γ ++ Δpre)) qs clos' Δ Ξ' →
      L.E[(Γ ++ Δpre) ++ Δ] ⊢ ok → clos.Nodup →
      (∀ q ∈ qs, q.2.maxBound = 0) → (∀ q ∈ qs, φC q.1 = none) →
      ∃ Δ' : Metalean.Ctx L.ζ L.ps.length (N + clos.length) (N + clos'.length),
        BindRawDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup φC clos
          (varTele ((Γ ++ X) ++ Ctx.substN (fun v : Var n => (Expr.var ⟨v.val, by have := Tele.le X; omega⟩ :
            Expr L.ζ L.ps.length N)) clos.length Δpre)) qs clos' Δ'
          (varTele ((Γ ++ X) ++ Ctx.substN (fun v : Var n => (Expr.var ⟨v.val, by have := Tele.le X; omega⟩ :
            Expr L.ζ L.ps.length N)) clos'.length (Δpre ++ Δ)))
  | [], clos, clos', Δpre, Δ, _, Ξ', h, _, _, _, _ => by
    cases h
    exact ⟨.nil, .nil⟩
  | (xi, rT) :: rest, clos, clos', Δpre, Δ, _, Ξ', h, hok, hnd, hmb, hfr => by
    cases h with
    | @cons _ _ _ _ _ _ ty A _ _ Δ_rest _ hxiFresh hxiNot hTyR hTyD hTyP hRest =>
    have hassoc : (Γ ++ Δpre) ++ ((Tele.nil.snoc A) ++ Δ_rest) = ((Γ ++ Δpre).snoc A) ++ Δ_rest := by
      rw [← Tele.append_assoc]; rfl
    rw [hassoc] at hok
    have hokA := ctxWF_append_left hok
    have hokP : L.E[Γ ++ Δpre] ⊢ ok := ctxWF_append_left (Δ := Tele.nil.snoc A) hokA
    obtain ⟨u, hAu⟩ : ∃ u, L.E[Γ ++ Δpre] ⊢ A : .sort u := by cases hokA with | snoc _ hA => exact hA
    have hφ' : ∀ fv v, extendFreeStack φP clos fv = some v →
        extendFreeStack φC clos fv = some (midRen (Tele.le X) clos.length v) := by
      intro fv v hv
      by_cases hm : fv ∈ clos
      · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
        rw [extendFreeStack_getElem φP clos hnd j hj] at hv
        cases hv
        rw [extendFreeStack_getElem φC clos hnd j hj]
        unfold midRen
        split
        · rename_i h; simp at h; omega
        · congr 1; apply Fin.ext; simp; omega
      · rw [extendFreeStack_not_mem φP clos fv hm] at hv
        rw [extendFreeStack_not_mem φC clos fv hm]
        cases hP : φP fv with
        | none => rw [hP] at hv; cases hv
        | some w =>
          rw [hP] at hv
          cases hv
          rw [hφ fv w hP]
          unfold midRen
          simp
    obtain ⟨hA', hpA'⟩ := exprDenotes_weaken_mid (X := X) (Δ := Δpre) hΓX (teleWF_of_ok hokP) hokP hTyD hTyP hTyR
      (hmb _ List.mem_cons_self) ⟨_, hAu⟩ hφ'
    have hσeq : A.subst (Subst.liftN (fun v : Var n => (Expr.var ⟨v.val, by have := Tele.le X; omega⟩ :
        Expr L.ζ L.ps.length N)) clos.length) = A.rename (midRen (Tele.le X) clos.length) := by
      rw [← Expr.subst_vars]
      congr 1
      funext v
      rw [subst_liftN_eq]
      unfold midRen
      split
      · rfl
      · congr 1; apply Fin.ext; simp only; omega
    obtain ⟨Δ'r, hbindR⟩ := bindRaw_weaken_mid hΓX hφ rest (xi :: clos) clos' (Δpre.snoc A) Δ_rest Ξ' hRest hok
      (List.nodup_cons.mpr ⟨hxiNot, hnd⟩) (fun q hq => hmb q (List.mem_cons_of_mem _ hq))
      (fun q hq => hfr q (List.mem_cons_of_mem _ hq))
    have hΞ : Ctx.substN (fun v : Var n => (Expr.var ⟨v.val, by have := Tele.le X; omega⟩ :
        Expr L.ζ L.ps.length N)) (xi :: clos).length (Δpre.snoc A) =
        (Ctx.substN (fun v : Var n => (Expr.var ⟨v.val, by have := Tele.le X; omega⟩ :
          Expr L.ζ L.ps.length N)) clos.length Δpre).snoc (A.rename (midRen (Tele.le X) clos.length)) := by
      rw [← hσeq]; rfl
    rw [hΞ] at hbindR
    have hΔeq : Δpre ++ ((Tele.nil.snoc A) ++ Δ_rest) = Δpre.snoc A ++ Δ_rest := by
      rw [← Tele.append_assoc]; rfl
    refine ⟨(Tele.nil.snoc (A.rename (midRen (Tele.le X) clos.length))) ++ Δ'r, ?_⟩
    rw [hΔeq]
    exact .cons (hfr _ List.mem_cons_self) hxiNot hTyR hA' hpA' hbindR


/-- A binder list extends by one binder read over the whole list. -/
theorem BindRawDenotes.snoc {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ}
    {pre : punitEnv.as ⟶ E.as} {B : BindingTable E pre}
    {nodes : Nat → Option expr_ast.Node} {levels : Nat → Option level_ast.Univ}
    {ps : List U32} {hnodup : ps.Nodup} {k : Nat} {φ₀ : U32 → Option (Var k)}
    {m m' : Nat} {clos clos' : List U32} {Ξ : Leap.EndStatement.LocalContext ζ ps.length (k + clos.length) m}
    {xs : List (U32 × RawTerm)} {Δ : Metalean.Ctx ζ ps.length (k + clos.length) (k + clos'.length)}
    {Ξ' : Leap.EndStatement.LocalContext ζ ps.length (k + clos'.length) m'}
    (h : BindRawDenotes E K B nodes levels ps hnodup φ₀ clos Ξ xs clos' Δ Ξ')
    {xi : U32} {rT : RawTerm} {ty : U32} {A : Expr ζ ps.length (k + clos'.length)}
    (hxiFresh : φ₀ xi = none) (hxiNot : xi ∉ clos') (hTyR : RawTermDenotes nodes ty rT)
    (hTyD : ExprDenotes E K B nodes levels ps hnodup Ξ' (extendFreeStack φ₀ clos') ty A)
    (hTyP : ExprProjTeleOK E B nodes ty A) :
    BindRawDenotes E K B nodes levels ps hnodup φ₀ clos Ξ (xs ++ [(xi, rT)]) (xi :: clos')
      (Δ ++ ((.nil : Metalean.Ctx ζ ps.length (k + clos'.length) (k + clos'.length)).snoc A)) (Ξ'.snocVar A) := by
  induction h with
  | nil => exact .cons hxiFresh hxiNot hTyR hTyD hTyP .nil
  | cons hf hn hr hd hp _ ih =>
    rw [Tele.append_assoc]
    exact .cons hf hn hr hd hp (ih hxiNot hTyD hTyP)


theorem closeStack_sort (l : U32) : ∀ (cs : List U32) (d : Nat), closeStack (.sort l) cs d = .sort l
  | [], _ => rfl
  | _ :: cs, d => closeStack_sort l cs (d + 1)

/-- **A motive's type.** A motive local's type, the Π over a family's index locals and its major premise into
the elimination sort, reads over a context `Γ` (its locals read through `φC`) as the Π over the index readings
`Δ_I` and the major premise's reading into the sort. -/
theorem motive_read {L : LogicalWorld} {K0 : Nat} {φC : U32 → Option (Var K0)}
    {Γ : Metalean.Ctx L.ζ L.ps.length 0 K0} {qsI : List (U32 × RawTerm)} {clos₁ : List U32}
    {Δ_I : Metalean.Ctx L.ζ L.ps.length K0 (K0 + clos₁.length)}
    (hI : BindRawDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup φC List.nil (varTele Γ) qsI clos₁ Δ_I
      (varTele (Γ ++ Δ_I)))
    {xM : U32} {rM : RawTerm} {tyM : U32} {Amaj : Expr L.ζ L.ps.length (K0 + clos₁.length)}
    (hxMφ : φC xM = none) (hxMnot : xM ∉ clos₁) (hMR : RawTermDenotes L.nodes tyM rM)
    (hMD : ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (varTele (Γ ++ Δ_I))
      (extendFreeStack φC clos₁) tyM Amaj)
    (hMP : ExprProjTeleOK L.E L.B L.nodes tyM Amaj)
    {elim : U32} {u : Level L.ps.length} (hu : UnivDenotes L.srcLevels L.ps L.hnodup elim u)
    {aM : U32} (haM : RawTermDenotes L.nodes aM (motiveRaw qsI xM rM elim)) :
    ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (varTele Γ) φC aM
      ((Δ_I ++ (Tele.nil.snoc Amaj)).pi (.sort u)) ∧
    ExprProjTeleOK L.E L.B L.nodes aM ((Δ_I ++ (Tele.nil.snoc Amaj)).pi (.sort u)) := by
  have hall := hI.snoc hxMφ hxMnot hMR hMD hMP
  have h := exprDenotes_bindRaw_stack false hall (fun _ h => by cases h) List.nodup_nil
    (rb := .sort elim) (b' := .sort u) (fun {eb} heb => by
      rw [closeStack_sort] at heb
      cases heb with
      | sort hc => exact ⟨.sort hc hu, .sort hc⟩)
    (by rw [motiveRaw, ← bindRaw_append] at haM; exact haM)
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  exact h


/-- **A major premise's type.** The family constant at its level list applied to the parameter and index
locals reads, when the constant resolves to the family and its levels read as `ls`, as the family's head applied to
the locals' variables. -/
theorem major_read {L : LogicalWorld} {n m : Nat} {Ξ : Leap.EndStatement.LocalContext L.ζ L.ps.length n m}
    {φ : U32 → Option (Var n)} {cname : U32} {us : List U32} {occ : Occurrence} {rc : RoleCoord (ζ := L.ζ)}
    {ls : List (Level L.ps.length)} {t : Expr L.ζ L.ps.length 0}
    (hres : L.B.resolve cname = some occ) (hco : L.B.coord occ = some rc)
    (hus : List.Forall₂ (UnivDenotes L.srcLevels L.ps L.hnodup) us ls)
    (hden : denoteCoord L.E L.B rc ls = some t)
    {xs : List U32} {vs : List (Var n)} (hxv : List.Forall₂ (fun x v => φ x = some v) xs vs)
    {e : U32} (he : RawTermDenotes L.nodes e ((xs.map RawTerm.free).foldl .app (.const cname us))) :
    ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ φ e ((vs.map Expr.var).foldl .app t.wkClosed) ∧
    ExprProjTeleOK L.E L.B L.nodes e ((vs.map Expr.var).foldl .app t.wkClosed) :=
  exprDenotes_freeSpine hxv (fun hh hr => by
    cases hr with
    | const hc => exact ⟨.const hc hres hco hus hden, .const hc⟩) e he


private theorem substBlock_free_not_app {xs : List U32} {d : Nat} {i : Nat} {f a : RawTerm}
    (h : (RawTerm.bound i).substBlock (xs.map RawTerm.free) d = .app f a) : False := by
  simp only [RawTerm.substBlock] at h
  split at h
  · cases h
  · split at h
    · simp [RawTerm.shift] at h
    · cases h

/-- Stripping gadget annotations off a term instantiated at free locals strips them off the term itself. -/
theorem unannotates_substBlock_inv {un bin : List (Option U32)} {xs : List U32} {d : Nat} {R q : RawTerm}
    (hU : Unannotates un bin R q) :
    ∀ {r : RawTerm}, r.substBlock (xs.map RawTerm.free) d = R →
      ∃ r', Unannotates un bin r r' ∧ q = r'.substBlock (xs.map RawTerm.free) d := by
  induction hU with
  | done hu hb =>
    intro r hr
    refine ⟨r, .done ?_ ?_, hr.symm⟩
    · rintro n us a rfl
      exact hu n us _ hr.symm
    · rintro n us x y rfl
      exact hb n us _ _ hr.symm
  | @unary n us a r' hn _ ih =>
    intro r hr
    cases r with
    | bound i => exact (substBlock_free_not_app hr).elim
    | app f a0 =>
      simp only [RawTerm.substBlock, RawTerm.app.injEq] at hr
      obtain ⟨hf, ha⟩ := hr
      cases f with
      | bound i => simp only [RawTerm.substBlock] at hf; split at hf <;> [cases hf; (split at hf <;> simp [RawTerm.shift] at hf)]
      | const n' us' =>
        simp only [RawTerm.substBlock, RawTerm.const.injEq] at hf
        obtain ⟨rfl, rfl⟩ := hf
        obtain ⟨r'', hU'', heq⟩ := ih ha
        exact ⟨r'', .unary hn hU'', heq⟩
      | _ => simp [RawTerm.substBlock] at hf
    | _ => simp [RawTerm.substBlock] at hr
  | @binary n us x y r' hn _ ih =>
    intro r hr
    cases r with
    | bound i => exact (substBlock_free_not_app hr).elim
    | app f y0 =>
      simp only [RawTerm.substBlock, RawTerm.app.injEq] at hr
      obtain ⟨hf, -⟩ := hr
      cases f with
      | bound i => exact (substBlock_free_not_app hf).elim
      | app g x0 =>
        simp only [RawTerm.substBlock, RawTerm.app.injEq] at hf
        obtain ⟨hg, hx⟩ := hf
        cases g with
        | bound i => simp only [RawTerm.substBlock] at hg; split at hg <;> [cases hg; (split at hg <;> simp [RawTerm.shift] at hg)]
        | const n' us' =>
          simp only [RawTerm.substBlock, RawTerm.const.injEq] at hg
          obtain ⟨rfl, rfl⟩ := hg
          obtain ⟨r'', hU'', heq⟩ := ih hx
          exact ⟨r'', .binary hn hU'', heq⟩
        | _ => simp [RawTerm.substBlock] at hg
      | _ => simp [RawTerm.substBlock] at hf
    | _ => simp [RawTerm.substBlock] at hr






/-- Instantiating the outer block of loose indices after an inner block of closed arguments is instantiating
both blocks at once. -/
theorem substBlock_substBlock_closed {xa xb : List RawTerm} (hxa : ∀ x ∈ xa, x.maxBound = 0)
    (hxb : ∀ x ∈ xb, x.maxBound = 0) : ∀ (r : RawTerm) (d : Nat),
    (r.substBlock xa (d + xb.length)).substBlock xb d = r.substBlock (xa ++ xb) d
  | .bound i, d => by
    have hcl : ∀ (x : RawTerm) (c a : Nat), x.maxBound = 0 → x.shift c a = x := fun x c a hx =>
      RawTerm.shift_of_maxBound_le (by omega)
    have hlen : (xa ++ xb).length = xa.length + xb.length := by simp
    by_cases hi : i < d
    · simp [RawTerm.substBlock, hi, show i < d + xb.length by omega]
    · by_cases hib : i < d + xb.length
      · -- an inner index: replaced by `xb`
        have hr : i - d < xb.length := by omega
        have hr' : i - d < (xa ++ xb).length := by simp; omega
        simp only [RawTerm.substBlock, hib, ↓reduceIte, hi, hr, ↓reduceDIte, hr']
        rw [List.getElem_append_right (by simp only [List.length_append]; omega)]
        have hk : (xa ++ xb).length - 1 - (i - d) - xa.length = xb.length - 1 - (i - d) := by omega
        simp only [hk]
      · by_cases hra : i - (d + xb.length) < xa.length
        · have hx := hxa _ (List.getElem_mem (show xa.length - 1 - (i - (d + xb.length)) < xa.length by omega))
          have hr' : i - d < (xa ++ xb).length := by simp; omega
          simp only [RawTerm.substBlock, hib, ↓reduceIte, hra, ↓reduceDIte, hcl _ 0 (d + xb.length) hx, hi, hr']
          rw [RawTerm.substBlock_of_maxBound_le (by omega), List.getElem_append_left (by simp only [List.length_append]; omega),
            hcl _ 0 d (hxa _ (List.getElem_mem _))]
          congr 1
          omega
        · simp only [RawTerm.substBlock, hib, ↓reduceIte, hra, ↓reduceDIte, List.length_append]
          split_ifs
          all_goals first | omega | (congr 1; omega)
  | .free _, _ | .sort _, _ | .const _ _, _ | .natLit _, _ | .strLit _, _ => rfl
  | .app f a, d => by
    simp only [RawTerm.substBlock, substBlock_substBlock_closed hxa hxb f d, substBlock_substBlock_closed hxa hxb a d]
  | .lam t b, d => by
    have := substBlock_substBlock_closed hxa hxb b (d + 1)
    rw [show d + 1 + xb.length = d + xb.length + 1 by omega] at this
    simp only [RawTerm.substBlock, substBlock_substBlock_closed hxa hxb t d, this]
  | .pi t b, d => by
    have := substBlock_substBlock_closed hxa hxb b (d + 1)
    rw [show d + 1 + xb.length = d + xb.length + 1 by omega] at this
    simp only [RawTerm.substBlock, substBlock_substBlock_closed hxa hxb t d, this]
  | .letE t v b, d => by
    have := substBlock_substBlock_closed hxa hxb b (d + 1)
    rw [show d + 1 + xb.length = d + xb.length + 1 by omega] at this
    simp only [RawTerm.substBlock, substBlock_substBlock_closed hxa hxb t d, substBlock_substBlock_closed hxa hxb v d,
      this]
  | .proj n i s, d => by
    simp only [RawTerm.substBlock, substBlock_substBlock_closed hxa hxb s d]


/-- Peeling the Π binders of a binder list leaves its body with the list's locals closed. -/
theorem peelRaw_bindRaw (B : RawTerm) : ∀ (xs : List (U32 × RawTerm)) (cs : List U32),
    PeelRaw (closeStack (bindRaw false xs B) cs 0) xs.length
      (closeStack B ((xs.map (·.1)).reverse ++ cs) 0)
  | [], cs => by simpa [bindRaw] using PeelRaw.zero
  | (x, T) :: rest, cs => by
    rw [show bindRaw false ((x, T) :: rest) B = binderRaw false T ((bindRaw false rest B).close x 0) from rfl,
      closeStack_binderRaw]
    simp only [binderRaw, List.length_cons]
    have h := peelRaw_bindRaw B rest (x :: cs)
    simp only [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
    exact .succ h





/-- Instantiating a constant-headed application keeps its head and instantiates its arguments. -/
theorem spine_substBlock_const (args : List RawTerm) (d : Nat) {n : U32} {us : List U32} :
    ∀ (r : RawTerm), (RawTerm.spine r).1 = .const n us →
      RawTerm.spine (r.substBlock args d) = (.const n us, (RawTerm.spine r).2.map (·.substBlock args d))
  | .app f a, h => by
    simp only [RawTerm.spine] at h
    simp only [RawTerm.substBlock, RawTerm.spine, spine_substBlock_const args d f h, List.map_append,
      List.map_cons, List.map_nil]
  | .const n' us', h => by
    simp only [RawTerm.spine] at h
    cases h
    simp [RawTerm.spine, RawTerm.substBlock]
  | .bound _, h | .free _, h | .sort _, h | .natLit _, h | .strLit _, h | .lam _ _, h | .pi _ _, h
  | .letE _ _ _, h | .proj _ _ _, h => by simp [RawTerm.spine] at h


theorem PeelRaw.functional {r a b : RawTerm} {n : Nat} (ha : PeelRaw r n a) (hb : PeelRaw r n b) : a = b := by
  induction ha with
  | zero => cases hb; rfl
  | succ _ ih => cases hb with | succ hb' => exact ih hb'







/-- Π types over relative telescopes on a common base are convertible when the extended contexts are entrywise
convertible and the bodies are. -/
theorem relPi_congr {ζ : Sigs} {E : Env ζ} (hE : EnvWF E) {ℓ n : Nat} {Γ : Metalean.Ctx ζ ℓ 0 n} {m : Nat}
    (Δ₁ Δ₂ : Metalean.Ctx ζ ℓ n m) {B₁ B₂ : Expr ζ ℓ m}
    (hEq : CtxEquiv E (Γ ++ Δ₁) (Γ ++ Δ₂)) (hok : E[Γ ++ Δ₁] ⊢ ok) (h : E[Γ ++ Δ₁] ⊢ B₁ ≡ B₂ typ) :
    E[Γ] ⊢ Δ₁.pi B₁ ≡ Δ₂.pi B₂ typ := by
  induction Δ₁ with
  | nil =>
    cases Δ₂ with
    | nil => exact h
    | snoc Δ₂' _ => have := Δ₂'.le; omega
  | snoc Δ₁ A₁ ih =>
    cases Δ₂ with
    | nil => have := Δ₁.le; omega
    | snoc Δ₂ A₂ =>
      cases hEq with
      | snoc hpre hA =>
        cases hok with
        | snoc hok0 _ =>
          exact ih Δ₂ hpre hok0 (TypeEq.forallE_congr' hE hok0 hA h)


/-- A reading moves to another binder count. -/
theorem exprDenotes_recast {L : LogicalWorld} {n n' : Nat} (hn : n = n') {Γ : Metalean.Ctx L.ζ L.ps.length 0 n}
    {φ : U32 → Option (Var n)} {e : U32} {A : Expr L.ζ L.ps.length n}
    (hd : ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (varTele Γ) φ e A) :
    ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (varTele (ctxRecast rfl hn Γ))
      (fun fv => (φ fv).map (Fin.cast hn)) e (exprRecast rfl hn A) := by
  subst hn
  have hφ : (fun fv => (φ fv).map (Fin.cast rfl)) = φ := by
    funext fv
    cases φ fv <;> rfl
  rw [hφ]
  exact hd

theorem ctxRecast_append_snoc {ζ : Sigs} {ℓ n n' : Nat} (hn : n = n') (hn1 : n + 1 = n' + 1)
    (Γ : Metalean.Ctx ζ ℓ 0 n) (A : Expr ζ ℓ n) :
    ctxRecast rfl hn1 (Γ.snoc A) = (ctxRecast rfl hn Γ).snoc (exprRecast rfl hn A) := by
  subst hn; rfl

theorem ctxEquiv_recast {ζ : Sigs} {E : Env ζ} {ℓ n n' : Nat} (hn : n = n') {Γ₁ Γ₂ : Metalean.Ctx ζ ℓ 0 n}
    (h : CtxEquiv E Γ₁ Γ₂) : CtxEquiv E (ctxRecast rfl hn Γ₁) (ctxRecast rfl hn Γ₂) := by
  subst hn; exact h

theorem ctxWF_recast {ζ : Sigs} {E : Env ζ} {ℓ n n' : Nat} (hn : n = n') {Γ : Metalean.Ctx ζ ℓ 0 n}
    (h : E[Γ] ⊢ ok) : E[ctxRecast rfl hn Γ] ⊢ ok := by
  subst hn; exact h


theorem exprProjTeleOK_recast {ζ : Sigs} {E : Env ζ} {pre : punitEnv.as ⟶ E.as} {B : BindingTable E pre}
    {nodes : Nat → Option expr_ast.Node} {ℓ n n' : Nat} (hn : n = n') {e : U32} {A : Expr ζ ℓ n}
    (h : ExprProjTeleOK E B nodes e A) : ExprProjTeleOK E B nodes e (exprRecast rfl hn A) := by
  subst hn; exact h

/-- Stacking locals over a base that already stacks `S` reads as stacking them over `S` at once. -/
theorem extendFreeStack_append_cast {k : Nat} (φ₀ : U32 → Option (Var k)) (S : List U32) :
    ∀ (clos : List U32) (h : k + S.length + clos.length = k + (clos ++ S).length) (fv : U32),
      (extendFreeStack (extendFreeStack φ₀ S) clos fv).map (Fin.cast h) = extendFreeStack φ₀ (clos ++ S) fv
  | [], _, fv => by
    simp only [extendFreeStack, List.nil_append]
    cases extendFreeStack φ₀ S fv <;> rfl
  | x :: clos, h, fv => by
    have ih := extendFreeStack_append_cast φ₀ S clos (by simp; omega) fv
    simp only [extendFreeStack, extendFree, List.cons_append]
    split
    · simp only [Option.map_some]
      congr 1
      apply Fin.ext
      simp
      omega
    · simp only [liftFree, Option.map_map]
      rw [← ih, Option.map_map]
      rfl

/-- **Rebasing a binder list.** A binder list read over a base that stacks the locals `S` reads over the base
below `S` with `S` added to its stacked locals: the contexts are the same up to the binder-count cast. -/
theorem BindRawDenotes.rebase {L : LogicalWorld} {k : Nat} {φ₀ : U32 → Option (Var k)} (S : List U32) :
    ∀ (qs : List (U32 × RawTerm)) (clos clos' : List U32)
      (Γ : Metalean.Ctx L.ζ L.ps.length 0 (k + S.length + clos.length))
      (Δ : Metalean.Ctx L.ζ L.ps.length (k + S.length + clos.length) (k + S.length + clos'.length)) {m' : Nat}
      (Ξ' : Leap.EndStatement.LocalContext L.ζ L.ps.length (k + S.length + clos'.length) m')
      (h₁ : k + S.length + clos.length = k + (clos ++ S).length)
      (h₂ : k + S.length + clos'.length = k + (clos' ++ S).length),
      BindRawDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (extendFreeStack φ₀ S) clos (varTele Γ) qs
        clos' Δ Ξ' →
      (∀ q ∈ qs, q.1 ∉ S) → (∀ x ∈ clos, x ∉ S) →
      ∃ Δ' : Metalean.Ctx L.ζ L.ps.length (k + (clos ++ S).length) (k + (clos' ++ S).length),
        BindRawDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup φ₀ (clos ++ S)
          (varTele (ctxRecast rfl h₁ Γ)) qs (clos' ++ S) Δ' (varTele (ctxRecast rfl h₂ (Γ ++ Δ))) ∧
        ctxRecast rfl h₂ (Γ ++ Δ) = ctxRecast rfl h₁ Γ ++ Δ'
  | [], clos, clos', Γ, Δ, _, Ξ', h₁, h₂, h, _, _ => by
    cases h
    exact ⟨.nil, .nil, rfl⟩
  | (xi, rT) :: rest, clos, clos', Γ, Δ, _, Ξ', h₁, h₂, h, hqS, hcS => by
    cases h with
    | @cons _ _ _ _ _ _ ty A _ _ Δ_rest _ hxiFresh hxiNot hTyR hTyD hTyP hRest =>
    have hxS : xi ∉ S := hqS _ List.mem_cons_self
    have hφx : φ₀ xi = none := by
      rw [extendFreeStack_not_mem φ₀ S xi hxS] at hxiFresh
      cases hφ : φ₀ xi with
      | none => rfl
      | some v => rw [hφ] at hxiFresh; cases hxiFresh
    have hxNot : xi ∉ clos ++ S := by
      simp only [List.mem_append, not_or]; exact ⟨hxiNot, hxS⟩
    have hA := exprDenotes_recast h₁ hTyD
    have hfun : (fun fv => (extendFreeStack (extendFreeStack φ₀ S) clos fv).map (Fin.cast h₁)) =
        extendFreeStack φ₀ (clos ++ S) := funext (extendFreeStack_append_cast φ₀ S clos h₁)
    rw [hfun] at hA
    have h₁' : k + S.length + (clos.length + 1) = k + (clos ++ S).length + 1 := by omega
    obtain ⟨Δ'r, hbR, heqR⟩ := BindRawDenotes.rebase S rest (xi :: clos) clos' (Γ.snoc A) Δ_rest Ξ' h₁' h₂ hRest
      (fun q hq => hqS q (List.mem_cons_of_mem _ hq))
      (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hxS
        · exact hcS x hx)
    have hsn : ctxRecast rfl h₁' (Γ.snoc A) = (ctxRecast rfl h₁ Γ).snoc (exprRecast rfl h₁ A) :=
      ctxRecast_append_snoc h₁ h₁' Γ A
    have hassoc : Γ ++ ((Tele.nil.snoc A) ++ Δ_rest) = (Γ.snoc A) ++ Δ_rest := by
      rw [← Tele.append_assoc]; rfl
    refine ⟨Tele.append (Tele.nil.snoc (exprRecast rfl h₁ A)) Δ'r, ?_, ?_⟩
    · rw [hassoc]
      have hb : BindRawDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup φ₀ (xi :: (clos ++ S))
          (varTele (ctxRecast rfl h₁' (Γ.snoc A))) rest (clos' ++ S) Δ'r
          (varTele (ctxRecast rfl h₂ (Γ.snoc A ++ Δ_rest))) := hbR
      rw [hsn] at hb
      exact .cons hφx hxNot hTyR hA (exprProjTeleOK_recast h₁ hTyP) hb
    · rw [hassoc]
      have he : ctxRecast rfl h₂ (Γ.snoc A ++ Δ_rest) = Tele.append (ctxRecast rfl h₁' (Γ.snoc A)) Δ'r := heqR
      rw [he, hsn]
      exact Tele.append_assoc (ctxRecast rfl h₁ Γ) (Tele.nil.snoc (exprRecast rfl h₁ A)) Δ'r


/-- Closed-form variant of `BindRawDenotes`: each binder's type is read at every handle of its raw type with
the stacked locals closed, over the binders before it. -/
inductive BindRawDenotesC {ζ : Sigs} (E : Env ζ) (K : HeadRuleSet ζ)
    {pre : punitEnv.as ⟶ E.as} (B : BindingTable E pre)
    (nodes : Nat → Option expr_ast.Node) (levels : Nat → Option level_ast.Univ)
    (ps : List U32) (hnodup : ps.Nodup) {k : Nat} (φ₀ : U32 → Option (Var k)) :
    {m m' : Nat} → (clos : List U32) →
    Leap.EndStatement.LocalContext ζ ps.length (k + clos.length) m →
    List (U32 × RawTerm) →
    (clos' : List U32) →
    Metalean.Ctx ζ ps.length (k + clos.length) (k + clos'.length) →
    Leap.EndStatement.LocalContext ζ ps.length (k + clos'.length) m' → Prop where
  | nil {m : Nat} {clos : List U32} {Ξ : Leap.EndStatement.LocalContext ζ ps.length (k + clos.length) m} :
      BindRawDenotesC E K B nodes levels ps hnodup φ₀ clos Ξ List.nil clos .nil Ξ
  | cons {m m' : Nat} {clos : List U32} {Ξ : Leap.EndStatement.LocalContext ζ ps.length (k + clos.length) m}
      {xi : U32} {rT : RawTerm} {A : Expr ζ ps.length (k + clos.length)}
      {rest : List (U32 × RawTerm)} {clos' : List U32}
      {Δ_rest : Metalean.Ctx ζ ps.length (k + (xi :: clos).length) (k + clos'.length)}
      {Ξ' : Leap.EndStatement.LocalContext ζ ps.length (k + clos'.length) m'} :
      φ₀ xi = none → xi ∉ clos →
      (∀ h, RawTermDenotes nodes h (closeStack rT clos 0) →
        ExprDenotes E K B nodes levels ps hnodup Ξ (liftFreeN clos.length φ₀) h A ∧ ExprProjTeleOK E B nodes h A) →
      BindRawDenotesC E K B nodes levels ps hnodup φ₀ (xi :: clos) (Ξ.snocVar A) rest clos' Δ_rest Ξ' →
      BindRawDenotesC E K B nodes levels ps hnodup φ₀ clos Ξ ((xi, rT) :: rest) clos'
        (((.nil : Metalean.Ctx ζ ps.length (k + clos.length) (k + clos.length)).snoc A) ++ Δ_rest) Ξ'

/-- A free-form binder list reads in closed form. -/
theorem BindRawDenotes.closed {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ}
    {pre : punitEnv.as ⟶ E.as} {B : BindingTable E pre}
    {nodes : Nat → Option expr_ast.Node} {levels : Nat → Option level_ast.Univ}
    {ps : List U32} {hnodup : ps.Nodup} {k : Nat} {φ₀ : U32 → Option (Var k)}
    {m m' : Nat} {clos clos' : List U32} {Ξ : Leap.EndStatement.LocalContext ζ ps.length (k + clos.length) m}
    {xs : List (U32 × RawTerm)} {Δ : Metalean.Ctx ζ ps.length (k + clos.length) (k + clos'.length)}
    {Ξ' : Leap.EndStatement.LocalContext ζ ps.length (k + clos'.length) m'}
    (h : BindRawDenotes E K B nodes levels ps hnodup φ₀ clos Ξ xs clos' Δ Ξ') :
    (∀ x ∈ clos, φ₀ x = none) → clos.Nodup →
    BindRawDenotesC E K B nodes levels ps hnodup φ₀ clos Ξ xs clos' Δ Ξ' := by
  induction h with
  | nil => intro _ _; exact .nil
  | @cons m m' clos Ξ xi rT ty A rest clos' Δ_rest Ξ' hxiFresh hxiNot hTyR hTyD hTyP hRest ih =>
    intro hfresh hnd
    refine .cons hxiFresh hxiNot (fun h hh => exprDenotes_closeStack hfresh hnd hTyD hTyP hTyR hh) (ih ?_ ?_)
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hxiFresh
      · exact hfresh x hx
    · exact List.nodup_cons.mpr ⟨hxiNot, hnd⟩



end Layered.Check
