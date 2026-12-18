import Layered.Nbe.FieldExchange
import Layered.Nbe.SupportSubst
import Layered.Nbe.RawSupport
import Layered.Nbe.NodeBridge
import Layered.Nbe.Sound.ProjectionAndEtaRules

/-!
# Soundness Preservation — Projection Telescope & `projType` Rules (3 Rules)

Proves `SoundnessMotive` preservation for the 3 remaining projection-typing rules:
1. `sound_projFieldsUses` (`Derives.projFieldsUses` → `MotiveProjFields`)
2. `sound_projFieldsAvoids` (`Derives.projFieldsAvoids` → `MotiveProjFields`)
3. `sound_projType` (`Derives.projType` → `MotiveProjType`), covering both:
   - non-`Prop` structures (`(L.E.get η).block.level ≠ .zero`, ordinary & recursive fields, via `pis = none`
     and `hLevelLe` + `GenericProjOK.of_allRecAllowed` / `GenericProjOK.mk_of_earlier`), and
   - `Prop`-level structures (`(L.E.get η).block.level = .zero`, both `gr = .io` and `gr = .full`,
     via `pis = some (cd.ty, ι.nparams, arity)` and `WorldAgreesC.propProjMotiveOK`).
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Kernel Metalean CategoryTheory
open Leap.EndStatement
  (Occurrence RoleCoord IndBlockDecor BindingTable LocalContext denoteCoord litC litN litL litS
   StageOwnerOK splitFields ExprDenotes UnivDenotes RawUnivDenotes fixedSpellings)

namespace Layered.Nbe.Sound

private abbrev cFootprint_mono := @CFootprint.of_sub
private abbrev cFootprint_bind := @CFootprint.mono

/-! ### 1. Inductive vs `forallE` Disjointness and Avoidance Bridges -/

open CoherentShape Presheaf in
theorem TypeEq_ind_ne_forallE {ζ : Sigs} {E : Env ζ} {ℓ n : Nat}
    {Γ : Metalean.Ctx ζ ℓ 0 n} {ι : IndSig} {η : Head ζ (.inductive ι)}
    {s : Fin ι.nsorts} {ls : Fin ι.nlevels → Level ℓ}
    {ps : Fin ι.nparams → Expr ζ ℓ n} {is : Fin (ι.nindices s) → Expr ζ ℓ n}
    {D : Expr ζ ℓ n} {B : Expr ζ ℓ (n + 1)}
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (h : E[Γ] ⊢ .ind η s ls ps is ≡ .forallE D B typ) : False := by
  have ⟨_, hl⟩ := h.left
  have ⟨_, hr⟩ := h.right
  have ⟨⟨_, hD⟩, ⟨_, hB⟩⟩ := hr.forallE_inv
  have hp : piAtom (Ty.pairOfTyping (⟨Γ, hΓ⟩ : CtxCat E ℓ).as hD hB) ∈
      ((rawInterpret (CodeAssignment.piLimit E ℓ) (⟨Γ, hΓ⟩ : CtxCat E ℓ) (.forallE D B)).app _ (𝟙 _).op
        fun _ ↦ ⊥).app (𝟙 _) := by
    rw [rawInterpret_forallE _ hD hB, RawFamily.mem_piAtom_pi_value_iff]
    simp
  rw [← h.rawInterpret_eq hΓ hE,
      rawInterpret_ind_typed _ (IndTyping.ofTyping (hE.inductiveWF η) hl) (hE.inductiveWF η),
      RawFamily.ind_value] at hp
  obtain ⟨_, _, hle⟩ := hp
  cases hle with
  | collapse hc => nomatch hc

theorem nodesAvoids_of_avoids {W : World} {g : GenContextC} {K : Std.U32 → Prop}
    {L : LogicalWorld} (hL : WorldAgreesC W g K L)
    {e : Std.U32} {i : Nat} (h : Avoids W e i) : NodesAvoids L.nodes e i := by
  induction h with
  | bound hw hne => exact .bound (hL.nodesAgree _ _ hw) hne
  | free hw => exact .free (hL.nodesAgree _ _ hw)
  | sort hw => exact .sort (hL.nodesAgree _ _ hw)
  | const hw => exact .const (hL.nodesAgree _ _ hw)
  | nat hw => exact .nat (hL.nodesAgree _ _ hw)
  | str hw => exact .str (hL.nodesAgree _ _ hw)
  | app hw _ _ ih1 ih2 => exact .app (hL.nodesAgree _ _ hw) ih1 ih2
  | lam hw _ _ ih1 ih2 => exact .lam (hL.nodesAgree _ _ hw) ih1 ih2
  | pi hw _ _ ih1 ih2 => exact .pi (hL.nodesAgree _ _ hw) ih1 ih2
  | letE hw _ _ _ ih1 ih2 ih3 => exact .letE (hL.nodesAgree _ _ hw) ih1 ih2 ih3
  | proj hw _ ih => exact .proj (hL.nodesAgree _ _ hw) ih

theorem avoids_of_nodesAvoids {W : World} {g : GenContextC} {K : Std.U32 → Prop}
    {L : LogicalWorld} (hL : WorldAgreesC W g K L)
    {e : Std.U32} {i : Nat} (h : NodesAvoids L.nodes e i) : Avoids W e i := by
  induction h with
  | bound hl hne => exact .bound (hL.nodesAgreeInv _ _ hl) hne
  | free hl => exact .free (hL.nodesAgreeInv _ _ hl)
  | sort hl => exact .sort (hL.nodesAgreeInv _ _ hl)
  | const hl => exact .const (hL.nodesAgreeInv _ _ hl)
  | nat hl => exact .nat (hL.nodesAgreeInv _ _ hl)
  | str hl => exact .str (hL.nodesAgreeInv _ _ hl)
  | app hl _ _ ih1 ih2 => exact .app (hL.nodesAgreeInv _ _ hl) ih1 ih2
  | lam hl _ _ ih1 ih2 => exact .lam (hL.nodesAgreeInv _ _ hl) ih1 ih2
  | pi hl _ _ ih1 ih2 => exact .pi (hL.nodesAgreeInv _ _ hl) ih1 ih2
  | letE hl _ _ _ ih1 ih2 ih3 => exact .letE (hL.nodesAgreeInv _ _ hl) ih1 ih2 ih3
  | proj hl _ ih => exact .proj (hL.nodesAgreeInv _ _ hl) ih

theorem exprDenotes_not_mentions_avoids {ζ : Sigs} {E : Env ζ}
    {pre : Metalean.Checker.Value.punitEnv.as ⟶ E.as} {B : BindingTable E pre}
    {nodes : Nat → Option expr_ast.Node} {srcLevels : Nat → Option level_ast.Univ}
    {ps : List Std.U32} {hnd : ps.Nodup} {k m : Nat}
    {Ξ : Leap.EndStatement.LocalContext ζ ps.length k m} {φ : Std.U32 → Option (Var k)}
    {e : Std.U32} {e' : Expr ζ ps.length k}
    (hden : ExprDenotes E .all B nodes srcLevels ps hnd Ξ φ e e')
    (hφ : ∀ x, φ x = none)
    {i : Nat} (hi : i < k)
    (hm : e'.mentions ⟨k - 1 - i, by omega⟩ = false) :
    NodesAvoids nodes e i := by
  induction hden generalizing i with
  | @bound n _ _ _ _ idx hlt hnd' =>
    have hne : idx.val ≠ i := by
      intro heq
      have hvar : (⟨n - 1 - idx.val, by omega⟩ : Var n) = ⟨n - 1 - i, by omega⟩ :=
        Fin.ext (by simp [heq])
      rw [hvar] at hm
      simp [Expr.mentions] at hm
    exact .bound hnd' hne
  | free _ hfx => rw [hφ] at hfx; cases hfx
  | sort hnd' _ => exact .sort hnd'
  | const hnd' _ _ _ _ => exact .const hnd'
  | natLit hnd' _ => exact .nat hnd'
  | strLit hnd' _ => exact .str hnd'
  | app hnd' _ _ ihf iha =>
    simp only [Expr.mentions, Bool.or_eq_false_iff] at hm
    exact .app hnd' (ihf hφ hi hm.1) (iha hφ hi hm.2)
  | @lam n _ _ φ' _ _ _ _ _ hnd' _ _ iht ihb =>
    simp only [Expr.mentions, Bool.or_eq_false_iff] at hm
    have hφ' : ∀ x, Leap.EndStatement.liftFree φ' x = none := fun x => by
      simp [Leap.EndStatement.liftFree, hφ]
    have hcast : (⟨n - 1 - i, by omega⟩ : Var n).castSucc = ⟨n + 1 - 1 - (i + 1), by omega⟩ :=
      Fin.ext (by simp; omega)
    rw [hcast] at hm
    exact .lam hnd' (iht hφ hi hm.1) (ihb hφ' (by omega) hm.2)
  | @pi n _ _ φ' _ _ _ _ _ hnd' _ _ iht ihb =>
    simp only [Expr.mentions, Bool.or_eq_false_iff] at hm
    have hφ' : ∀ x, Leap.EndStatement.liftFree φ' x = none := fun x => by
      simp [Leap.EndStatement.liftFree, hφ]
    have hcast : (⟨n - 1 - i, by omega⟩ : Var n).castSucc = ⟨n + 1 - 1 - (i + 1), by omega⟩ :=
      Fin.ext (by simp; omega)
    rw [hcast] at hm
    exact .pi hnd' (iht hφ hi hm.1) (ihb hφ' (by omega) hm.2)
  | @letE n _ _ φ' _ _ _ _ _ _ _ hnd' _ _ _ iht ihv ihb =>
    simp only [Expr.mentions, Bool.or_eq_false_iff] at hm
    have hφ' : ∀ x, Leap.EndStatement.liftFree φ' x = none := fun x => by
      simp [Leap.EndStatement.liftFree, hφ]
    have hcast : (⟨n - 1 - i, by omega⟩ : Var n).castSucc = ⟨n + 1 - 1 - (i + 1), by omega⟩ :=
      Fin.ext (by simp; omega)
    rw [hcast] at hm
    exact .letE hnd' (iht hφ hi hm.1.1) (ihv hφ hi hm.1.2) (ihb hφ' (by omega) hm.2)
  | proj hnd' _ _ _ _ _ _ _ _ _ _ ihs =>
    simp only [Metalean.Checker.Value.canonicalProjTerm, Metalean.Checker.Value.derivedProjTerm,
      Expr.mentions, Bool.or_eq_false_iff] at hm
    exact .proj hnd' (ihs hφ hi hm.2)

theorem piBodyAt_unique {nodes : Nat → Option expr_ast.Node} {root : Std.U32}
    {k : Nat} {b₁ b₂ : Std.U32}
    (h1 : PiBodyAt nodes root k b₁) (h2 : PiBodyAt nodes root k b₂) : b₁ = b₂ := by
  induction h1 generalizing b₂ with
  | zero hnd1 =>
    cases h2 with
    | zero hnd2 => rw [hnd1] at hnd2; cases hnd2; rfl
  | succ hnd1 _ ih =>
    cases h2 with
    | succ hnd2 hb2 => rw [hnd1] at hnd2; cases hnd2; exact ih hb2

theorem piBodyAt_step {nodes : Nat → Option expr_ast.Node} {root : Std.U32}
    {k : Nat} {b d₂ b₂ : Std.U32}
    (h1 : PiBodyAt nodes root k b) (hnd : nodes b.val = some (.Pi d₂ b₂)) :
    PiBodyAt nodes root (k + 1) b₂ := by
  induction h1 with
  | zero hnd0 => exact .succ hnd0 (.zero hnd)
  | succ hnd0 _ ih => exact .succ hnd0 (ih hnd)

/-! ### 2. `ProjFieldsPermAux` Congruence & Exact `RepC` Step for `.pi` -/

private theorem projFieldsPermAux_none_congr {W : World} {L : LogicalWorld} {n : Nat}
    {Γ : Metalean.Ctx L.ζ L.ps.length 0 n} {ρ : VarMap L.ζ L.ps.length n}
    {s : CVal} {owner : Std.U32} {prop : Bool} {Post : Expr L.ζ L.ps.length n → Prop}
    (hΓ : L.E[Γ] ⊢ ok)
    (hPostCongr : ∀ A B u, (L.E[Γ] ⊢ A ≡ B : .sort u) → Post A → Post B)
    {k f : Nat} {A B : Expr L.ζ L.ps.length n} {u : Level L.ps.length}
    (hAB : L.E[Γ] ⊢ A ≡ B : .sort u)
    (hA : ProjFieldsPermAux W L Γ ρ s owner prop Post none k f A) :
    ProjFieldsPermAux W L Γ ρ s owner prop Post none k f B := by
  cases k with
  | zero => exact hPostCongr A B u hAB hA
  | succ k' =>
    intro D B' u' hBpi
    have hApi : L.E[Γ] ⊢ A ≡ .forallE D B' : .sort u' := by
      have huEq : u = u' := TypeEq.sort_inj L.hE hΓ
        (Defeq.uniqTy L.hE hΓ hAB.right hBpi.left)
      exact (huEq ▸ hAB).trans hBpi
    exact hA D B' u' hApi

private theorem projFieldsPermAux_zero_congr {W : World} {L : LogicalWorld} {n : Nat}
    {Γ : Metalean.Ctx L.ζ L.ps.length 0 n} {ρ : VarMap L.ζ L.ps.length n}
    {s : CVal} {owner : Std.U32} {prop : Bool} {Post : Expr L.ζ L.ps.length n → Prop}
    (hΓ : L.E[Γ] ⊢ ok)
    (hPostCongr : ∀ A B u, (L.E[Γ] ⊢ A ≡ B : .sort u) → Post A → Post B)
    {root : Std.U32} {base k f : Nat} {A B : Expr L.ζ L.ps.length n} {u : Level L.ps.length}
    (hAB : L.E[Γ] ⊢ A ≡ B : .sort u)
    (hA : ProjFieldsPermAux W L Γ ρ s owner prop Post (some (root, base, 0)) k f A) :
    ProjFieldsPermAux W L Γ ρ s owner prop Post (some (root, base, 0)) k f B := by
  cases k with
  | zero => exact hPostCongr A B u hAB hA
  | succ k' =>
    intro D B' u' hBpi
    have hApi : L.E[Γ] ⊢ A ≡ .forallE D B' : .sort u' := by
      have huEq : u = u' := TypeEq.sort_inj L.hE hΓ
        (Defeq.uniqTy L.hE hΓ hAB.right hBpi.left)
      exact (huEq ▸ hAB).trans hBpi
    exact hA D B' u' hApi

private theorem subst_comp_lift_extend {ζ : Sigs} {ℓ k n : Nat}
    (sub : Subst ζ ℓ k n) (a : Expr ζ ℓ n) :
    Subst.comp sub.lift (Subst.id.extend a) = sub.extend a := by
  funext v
  cases v using Fin.lastCases with
  | last => simp [Subst.comp, Subst.lift_last, Expr.subst_var, Subst.extend_last]
  | cast w =>
    simp only [Subst.comp, Subst.lift_castSucc, Subst.extend_castSucc]
    exact Expr.inst_wk (sub w) a

private theorem subst_comp_lift_lift_extend {ζ : Sigs} {ℓ k n : Nat}
    (sub : Subst ζ ℓ k n) (a : Expr ζ ℓ n) :
    Subst.comp sub.lift.lift (Subst.id.extend a).lift = (sub.extend a).lift := by
  funext v
  cases v using Fin.lastCases with
  | last => simp [Subst.comp, Subst.lift_last, Expr.subst_var]
  | cast w =>
    simp only [Subst.comp, Subst.lift_castSucc]
    cases w using Fin.lastCases with
    | last =>
      simp [Subst.lift_last, Subst.extend_last, Expr.wk, Expr.wkFrom, Ren.wkFrom,
        Subst.lift_castSucc, Expr.subst_var]
    | cast u =>
      simp only [Subst.lift_castSucc, Subst.extend_castSucc]
      rw [Expr.wk, Expr.wkFrom, Expr.wk, Expr.wkFrom, Expr.rename_subst, Expr.rename_subst]
      have h1 : (((Subst.id : Subst ζ ℓ n n).extend a).lift.precomp (Ren.wkFrom (n + 1))).precomp
          (Ren.wkFrom n) = Subst.rename (Ren.wkFrom n) Subst.id := by
        funext x
        simp [Subst.precomp, Ren.wkFrom, x.isLt, Subst.lift_castSucc, Subst.extend_castSucc,
          Subst.id, Subst.rename, Expr.wk, Expr.wkFrom]
      rw [h1, ← Expr.subst_rename, Expr.subst_id]

private theorem cenv_below_restricts_push {d : Nat} {σ σ' : CEnv} {a : CVal}
    (hσ : σ.Below d) (ha : a.Below d) (hres : σ'.Restricts (σ.push a)) :
    σ'.Below d := by
  cases σ' with
  | mk s cs =>
    constructor
    intro v hv
    obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hv
    have hcell' : (CEnv.mk s cs).cell i = some v := by
      simp [CEnv.cell, CEnv.cells, List.getElem?_eq_getElem hi, hget]
    have hcell := hres.2 i v hcell'
    cases i with
    | zero =>
      simp only [CEnv.push, CEnv.cell, CEnv.cells, List.getElem?_cons_zero] at hcell
      cases hcell; exact ha
    | succ j =>
      simp only [CEnv.push, CEnv.cell, CEnv.cells, List.getElem?_cons_succ] at hcell
      have hcells : ∀ a, some a ∈ σ.cells → a.Below d := by cases hσ with | mk h => exact h
      cases σ with
      | mk s0 cs0 =>
        simp only [CEnv.cells] at hcell hcells
        cases hget0 : cs0[j]? with
        | none => simp [hget0] at hcell
        | some opt =>
          simp [hget0] at hcell; subst hcell
          exact hcells v (List.mem_of_getElem? hget0)

private theorem exprProjTeleOK_pi_inv {ζ : Sigs} {E : Env ζ}
    {pre : Metalean.Checker.Value.punitEnv.as ⟶ E.as} {B : BindingTable E pre}
    {nodes : Nat → Option expr_ast.Node} {ℓ n : Nat} {e d b : Std.U32}
    {d' : Expr ζ ℓ n} {b' : Expr ζ ℓ (n + 1)}
    (hnd : nodes e.val = some (.Pi d b))
    (hpt : ExprProjTeleOK E B nodes e (.forallE d' b')) :
    ExprProjTeleOK E B nodes d d' ∧ ExprProjTeleOK E B nodes b b' := by
  cases hpt with
  | pi hnd' hd hb => rw [hnd] at hnd'; cases hnd'; exact ⟨hd, hb⟩
  | const hnd' | natLit hnd' | strLit hnd' => rw [hnd] at hnd'; cases hnd'

/-- Exact syntactic `RepC` transport across `Derives.inst (.pi dT σT bT) a T'` when `bT` is
a syntactic `Pi` node `L.nodes bT.val = some (.Pi d₂ b₂)`. Works uniformly for both instantiated
arguments (`a' : D₀`) and avoided fields (`Avoids W bT 0`, `B₀ = R_expr.wk`). -/
private theorem repC_inst_pi_next {W : World} {g : GenContextC} {K : Std.U32 → Prop}
    {L : LogicalWorld} (hL : WorldAgreesC W g K L)
    {Δ : Ctx} {d n : Nat} {Γ : Metalean.Ctx L.ζ L.ps.length 0 n} {ρ : VarMap L.ζ L.ps.length n}
    {dT bT d₂ b₂ : Std.U32} {σT : CEnv} {a T' : CVal}
    {D₀ R_expr : Expr L.ζ L.ps.length n} {B₀ : Expr L.ζ L.ps.length (n + 1)}
    (hTRep : RepC W L Γ ρ (.pi dT σT bT) (.forallE D₀ B₀))
    (hndB : L.nodes bT.val = some (.Pi d₂ b₂))
    (hdInst : Derives W Δ (.inst (.pi dT σT bT) a T'))
    (hσTB : σT.Below d) (haB : a.Below d)
    (hval : (∃ a', (L.E[Γ] ⊢ a' : D₀) ∧ RepC W L Γ ρ a a' ∧
              R_expr = B₀.subst (Subst.id.extend a')) ∨
            (Avoids W bT 0 ∧ B₀ = R_expr.wk)) :
    ∃ σT', T' = .pi d₂ σT' b₂ ∧ T'.Below d ∧ RepC W L Γ ρ T' R_expr := by
  generalize hf : Form.inst (.pi dT σT bT) a T' = form at hdInst
  cases hdInst with
  | instPi hev =>
    cases hf
    generalize hfe : Form.eval (σT.push a) bT T' = fe at hev
    cases hev with
    | pi hndW hAgree hRes =>
      cases hfe
      have hndEq := hL.nodesAgree _ _ hndW
      rw [hndB] at hndEq; cases hndEq
      rename_i σT'
      have hT'B : (CVal.pi d₂ σT' b₂).Below d := .pi (cenv_below_restricts_push hσTB haB hRes)
      cases hTRep with
      | @pi _ _ _ ps₁ hnd₁ k₁ m₁ Ξ₁ φ₁ ls₁ sub₁ d₁ b₁ vals₁ hs₁ hET₁ hfm₁ hcb₁ hcell₁ hrep₁ _ _ hb₁ hbpt₁ =>
        cases hb₁ with
        | @pi _ _ _ _ _ _ _ d₂' b₂' hndB' hd₂ hb₂ =>
          rw [hndB] at hndB'; cases hndB'
          obtain ⟨hd₂pt, hb₂pt⟩ := exprProjTeleOK_pi_inv hndB hbpt₁
          have hs' : SubstDenotesC ps₁ L.ps σT'.subst ls₁ := by
            have hsubEq : σT'.subst = σT.subst := by
              have h1 := hRes.1
              have h2 : (σT.push a).substOpt = σT.substOpt := by cases σT; rfl
              simp only [CEnv.subst, h1, h2]
            rwa [hsubEq]
          have hcb' : ∀ j v, σT'.cell j = some v → j < k₁ + 1 := by
            intro j v hj
            have hc := hRes.2 j v hj
            cases j with
            | zero => omega
            | succ j' =>
              simp only [CEnv.push, CEnv.cell, CEnv.cells, List.getElem?_cons_succ] at hc
              have hlt := hcb₁ j' v hc
              omega
          let vals_next : Fin (k₁ + 1) → CVal := fun i =>
            if h0 : i.val = 0 then a else vals₁ ⟨i.val - 1, by omega⟩
          rcases hval with ⟨a', ha'Ty, ha'Rep, rfl⟩ | ⟨hav0, hB₀Wk⟩
          · let sub_next : Subst L.ζ L.ps.length (k₁ + 1) n := sub₁.extend a'
            have hET' : Metalean.Checker.Value.EnvTyped L.E Γ sub_next := fun v => by
              cases v using Fin.lastCases with
              | last => exact ⟨_, by simpa [sub_next] using ha'Ty⟩
              | cast w => simpa [sub_next] using hET₁ w
            have hcell' : ∀ i (hi : i < k₁ + 1),
                (¬ Avoids W d₂ i ∨ ¬ Avoids W b₂ (i + 1)) →
                σT'.cell i = some (vals_next ⟨i, hi⟩) := by
              intro i hi hnav
              have hnav_bT : ¬ Avoids W bT i := fun hav => by
                cases hav with
                | pi hw hd hb =>
                  rw [hndW] at hw; cases hw
                  rcases hnav with h | h
                  · exact h hd
                  · exact h hb
                | bound hw _ | free hw | sort hw | const hw | nat hw | str hw | app hw _ _
                | lam hw _ _ | letE hw _ _ _ | proj hw _ => rw [hndW] at hw; cases hw
              rw [← hAgree.2 i hnav_bT]
              cases i with
              | zero => simp [vals_next, CEnv.push, CEnv.cell, CEnv.cells]
              | succ j =>
                simp only [vals_next, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
                  Nat.add_sub_cancel, CEnv.push, CEnv.cell, CEnv.cells, List.getElem?_cons_succ]
                exact hcell₁ j (by omega) (Or.inr hnav_bT)
            have hrep' : ∀ i (hi : i < k₁ + 1),
                (¬ Avoids W d₂ i ∨ ¬ Avoids W b₂ (i + 1)) →
                RepC W L Γ ρ (vals_next ⟨i, hi⟩) (sub_next ⟨k₁ + 1 - 1 - i, by omega⟩) := by
              intro i hi hnav
              have hnav_bT : ¬ Avoids W bT i := fun hav => by
                cases hav with
                | pi hw hd hb =>
                  rw [hndW] at hw; cases hw
                  rcases hnav with h | h
                  · exact h hd
                  · exact h hb
                | bound hw _ | free hw | sort hw | const hw | nat hw | str hw | app hw _ _
                | lam hw _ _ | letE hw _ _ _ | proj hw _ => rw [hndW] at hw; cases hw
              cases i with
              | zero =>
                have hlast : (⟨k₁ + 1 - 1 - 0, by omega⟩ : Var (k₁ + 1)) = Fin.last k₁ :=
                  Fin.ext (by simp)
                rw [hlast]
                simp only [vals_next, ↓reduceDIte, sub_next, Subst.extend_last]
                exact ha'Rep
              | succ j =>
                have hcs : (⟨k₁ + 1 - 1 - (j + 1), by omega⟩ : Var (k₁ + 1)) =
                    Fin.castSucc ⟨k₁ - 1 - j, by omega⟩ := Fin.ext (by simp; omega)
                rw [hcs]
                simp only [vals_next, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
                  Nat.add_sub_cancel, sub_next, Subst.extend_castSucc]
                exact hrep₁ j (by omega) (Or.inr hnav_bT)
            have hR_eq : ((Expr.forallE d₂' b₂'){ls₁}.subst sub₁.lift).subst (Subst.id.extend a') =
                .forallE ((d₂'{ls₁}).subst sub_next) ((b₂'{ls₁}).subst sub_next.lift) := by
              simp only [Expr.inst_forallE, Expr.subst_forallE, Expr.subst_subst,
                subst_comp_lift_extend, subst_comp_lift_lift_extend, sub_next]
            refine ⟨σT', rfl, hT'B, ?_⟩
            rw [hR_eq]
            exact RepC.pi vals_next hs' hET' (FreeMapSound.extend a' hfm₁) hcb' hcell' hrep' hd₂ hd₂pt hb₂ hb₂pt
          · let sub_next : Subst L.ζ L.ps.length (k₁ + 1) n := sub₁.extend (.sort .zero)
            have hET' : Metalean.Checker.Value.EnvTyped L.E Γ sub_next := fun v => by
              cases v using Fin.lastCases with
              | last => exact ⟨.sort (.succ .zero), by simpa [sub_next] using Defeq.sortDF⟩
              | cast w => simpa [sub_next] using hET₁ w
            have hcell' : ∀ i (hi : i < k₁ + 1),
                (¬ Avoids W d₂ i ∨ ¬ Avoids W b₂ (i + 1)) →
                σT'.cell i = some (vals_next ⟨i, hi⟩) := by
              intro i hi hnav
              have hnav_bT : ¬ Avoids W bT i := fun hav => by
                cases hav with
                | pi hw hd hb =>
                  rw [hndW] at hw; cases hw
                  rcases hnav with h | h
                  · exact h hd
                  · exact h hb
                | bound hw _ | free hw | sort hw | const hw | nat hw | str hw | app hw _ _
                | lam hw _ _ | letE hw _ _ _ | proj hw _ => rw [hndW] at hw; cases hw
              cases i with
              | zero => exact absurd hav0 hnav_bT
              | succ j =>
                rw [← hAgree.2 (j + 1) hnav_bT]
                simp only [vals_next, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
                  Nat.add_sub_cancel, CEnv.push, CEnv.cell, CEnv.cells, List.getElem?_cons_succ]
                exact hcell₁ j (by omega) (Or.inr hnav_bT)
            have hrep' : ∀ i (hi : i < k₁ + 1),
                (¬ Avoids W d₂ i ∨ ¬ Avoids W b₂ (i + 1)) →
                RepC W L Γ ρ (vals_next ⟨i, hi⟩) (sub_next ⟨k₁ + 1 - 1 - i, by omega⟩) := by
              intro i hi hnav
              have hnav_bT : ¬ Avoids W bT i := fun hav => by
                cases hav with
                | pi hw hd hb =>
                  rw [hndW] at hw; cases hw
                  rcases hnav with h | h
                  · exact h hd
                  · exact h hb
                | bound hw _ | free hw | sort hw | const hw | nat hw | str hw | app hw _ _
                | lam hw _ _ | letE hw _ _ _ | proj hw _ => rw [hndW] at hw; cases hw
              cases i with
              | zero => exact absurd hav0 hnav_bT
              | succ j =>
                have hcs : (⟨k₁ + 1 - 1 - (j + 1), by omega⟩ : Var (k₁ + 1)) =
                    Fin.castSucc ⟨k₁ - 1 - j, by omega⟩ := Fin.ext (by simp; omega)
                rw [hcs]
                simp only [vals_next, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
                  Nat.add_sub_cancel, sub_next, Subst.extend_castSucc]
                exact hrep₁ j (by omega) (Or.inr hnav_bT)
            have hR_eq : R_expr = .forallE ((d₂'{ls₁}).subst sub_next) ((b₂'{ls₁}).subst sub_next.lift) := by
              have h1 : R_expr = R_expr.wk.subst (Subst.id.extend (.sort .zero)) :=
                (Expr.inst_wk R_expr (.sort .zero)).symm
              rw [h1, ← hB₀Wk]
              simp only [Expr.inst_forallE, Expr.subst_forallE, Expr.subst_subst,
                subst_comp_lift_extend, subst_comp_lift_lift_extend, sub_next]
            refine ⟨σT', rfl, hT'B, ?_⟩
            rw [hR_eq]
            exact RepC.pi vals_next hs' hET' (FreeMapSound.extend (.sort .zero) hfm₁) hcb' hcell' hrep' hd₂ hd₂pt hb₂ hb₂pt
        | bound _ hnd' | free hnd' _ | sort hnd' _ | const hnd' _ _ _ _
        | natLit hnd' _ | strLit hnd' _ | app hnd' _ _ | lam hnd' _ _
        | letE hnd' _ _ _ | proj hnd' _ _ _ _ _ _ _ _ _ _ =>
          rw [hndB] at hnd'; cases hnd'
    | bound hndW _ | free hndW _ | sort hndW _ _ | const hndW _ _ _
    | nat hndW | str hndW | lam hndW _ _ | app hndW _ _ _ | letE hndW _ _ | proj hndW _ _ =>
      cases hfe
      have hndEq := hL.nodesAgree _ _ hndW
      rw [hndB] at hndEq; cases hndEq
    | _ => cases hfe
  | _ => cases hf

/-! ### 3. `sound_projFieldsUses` & `sound_projFieldsAvoids` -/

theorem sound_projFieldsUses {W : World} {g : GenContextC} {Δ : Ctx}
    {s : CVal} {n : Std.U32} {prop : Bool} {f i : Nat} {T P D fv T' R : CVal}
    (hlt : f < i)
    (hdWhnf : Derives W Δ (.whnf T P))
    (ihWhnf : SoundnessMotive W g Δ (.whnf T P))
    (hIsPi : IsPi P)
    (ihDom : prop = true → SoundnessMotive W g Δ (.dom P D))
    (ihGuard : prop = true → SoundnessMotive W g Δ (.propGuard prop D))
    (ihProj : SoundnessMotive W g Δ (.project s n f fv))
    (hdInst : Derives W Δ (.inst P fv T'))
    (ihInst : SoundnessMotive W g Δ (.inst P fv T'))
    (ihRest : SoundnessMotive W g Δ (.projFields s n prop (f + 1) i T' R)) :
    SoundnessMotive W g Δ (.projFields s n prop f i T R) := by
  have hfoot_w : ∀ x, Form.inputNames W Δ (.whnf T P) x →
      Form.inputNames W Δ (.projFields s n prop f i T R) x := by
    intro x hx
    rcases hx with hx | hx
    · exact .inl hx
    · exact .inr (.inr (.inr hx))
  have hfoot_dom : ∀ x, Form.inputNames W Δ (.dom P D) x →
      CFootprint W g (Form.inputNames W Δ (.projFields s n prop f i T R)) x := by
    intro x hx
    rcases hx with hx | hx
    · exact .ofKey (.inl hx)
    · exact cFootprint_mono hfoot_w (ihWhnf.1 x hx)
  have hfoot_guard : prop = true → ∀ x, Form.inputNames W Δ (.propGuard prop D) x →
      CFootprint W g (Form.inputNames W Δ (.projFields s n prop f i T R)) x := by
    intro hp x hx
    rcases hx with hx | hx
    · exact .ofKey (.inl hx)
    · exact cFootprint_bind hfoot_dom ((ihDom hp).1 x hx)
  have hfoot_proj : ∀ x, Form.inputNames W Δ (.project s n f fv) x →
      Form.inputNames W Δ (.projFields s n prop f i T R) x := by
    intro x hx
    rcases hx with hx | hx | rfl
    · exact .inl hx
    · exact .inr (.inl hx)
    · exact .inr (.inr (.inl rfl))
  have hfoot_inst : ∀ x, Form.inputNames W Δ (.inst P fv T') x →
      CFootprint W g (Form.inputNames W Δ (.projFields s n prop f i T R)) x := by
    intro x hx
    rcases hx with hx | hx | hx
    · exact .ofKey (.inl hx)
    · exact cFootprint_mono hfoot_w (ihWhnf.1 x hx)
    · exact cFootprint_mono hfoot_proj (ihProj.1 x hx)
  have hfoot_rest : ∀ x, Form.inputNames W Δ (.projFields s n prop (f + 1) i T' R) x →
      CFootprint W g (Form.inputNames W Δ (.projFields s n prop f i T R)) x := by
    intro x hx
    rcases hx with hx | hx | rfl | hx
    · exact .ofKey (.inl hx)
    · exact .ofKey (.inr (.inl hx))
    · exact .ofKey (.inr (.inr (.inl rfl)))
    · exact cFootprint_bind hfoot_inst (ihInst.1 x hx)
  refine ⟨fun c hc => cFootprint_bind hfoot_rest (ihRest.1 c hc), ?_⟩
  intro L hL dep _ Γ ρ T₀' Post pis hΓ hρ hloc hsB hTB hsTyped hPostCongr hValPis hTRep hTSort hperm
  have hLw := hL.of_sub hfoot_w
  have hLdom := hL.mono hfoot_dom
  have hLproj := hL.of_sub hfoot_proj
  have hLinst := hL.mono hfoot_inst
  have hLrest := hL.mono hfoot_rest
  have hsubEq : i - f = (i - (f + 1)) + 1 := by omega
  have hpermAux : ProjFieldsPermAux W L Γ ρ s n prop Post pis ((i - (f + 1)) + 1) f T₀' :=
    hsubEq ▸ hperm.2
  cases pis with
  | none =>
    obtain ⟨uT, hT₀Sort⟩ := hTSort (Or.inl rfl)
    obtain ⟨hPB, P', hPRep, hTP⟩ :=
      ihWhnf.2 L hLw dep Γ ρ T₀' hΓ hρ hloc hTB hTRep ⟨.sort uT, hT₀Sort⟩
    have hTP' := hTP (.sort uT) hT₀Sort
    obtain ⟨D₀, B₀, rfl⟩ : ∃ D₀ B₀, P' = .forallE D₀ B₀ := by
      cases P with
      | pi _ _ _ | lamType _ _ _ => cases hPRep; exact ⟨_, _, rfl⟩
      | sort _ | nat _ | str _ | neutral _ _ | lam _ _ _ | unused => cases hIsPi
    obtain ⟨p', hp'Rep, hp'Ty, hCont⟩ := hpermAux D₀ B₀ uT hTP'
    obtain ⟨hfvB, fv', hfv'Rep, hp'fv'⟩ :=
      (ihProj.2 L hLproj dep Γ ρ hΓ hρ hloc hsB).2 p' hp'Rep ⟨D₀, hp'Ty⟩
    have hp'fv'Eq := hp'fv' D₀ hp'Ty
    have ⟨⟨_, _⟩, ⟨uB, hB₀Sort⟩⟩ := Defeq.forallE_inv hTP'.right
    obtain ⟨hT'B, T₁', hT₁Rep, hBT₁⟩ :=
      (ihInst.2 L hLinst dep Γ ρ D₀ B₀ uT hΓ hρ hloc hPB hfvB hPRep hTP'.right).1
        fv' hp'fv'Eq.right (Or.inl hfv'Rep)
    have hB_fv_sort : L.E[Γ] ⊢ B₀.subst (Subst.id.extend fv') : .sort uB := by
      simpa [Expr.inst] using hB₀Sort.substitution (SubstWF.inst hΓ hp'fv'Eq.right)
    have hB_p_fv : L.E[Γ] ⊢ B₀.subst (Subst.id.extend p') ≡ B₀.subst (Subst.id.extend fv') : .sort uB := by
      have hsubEq' : L.E[Γ] ⊢ Subst.id.extend p' ≡ Subst.id.extend fv' ⊣ Γ.snoc D₀ :=
        SubstEq.extend (by simpa [Expr.subst_id] using hp'fv'Eq) (SubstWF.id hΓ)
      exact (CtxWF.teleWF (hΓ.snoc ⟨_, hp'Ty.regular.choose_spec⟩)).substitution_congr hsubEq' hB₀Sort
    have hB_T₁ : L.E[Γ] ⊢ B₀.subst (Subst.id.extend p') ≡ T₁' : .sort uB :=
      hB_p_fv.trans (hBT₁ uB hB_fv_sort)
    have hCont' : ProjFieldsPermAux W L Γ ρ s n prop Post none (i - (f + 1)) (f + 1) T₁' :=
      projFieldsPermAux_none_congr hΓ hPostCongr hB_T₁ hCont
    exact ihRest.2 L hLrest dep Γ ρ T₁' Post none hΓ hρ hloc hsB hT'B hsTyped hPostCongr
      (fun _ _ _ h => by cases h) hT₁Rep (fun _ => ⟨uB, hB_T₁.right⟩) ⟨by omega, hCont'⟩
  | some pinfo =>
    rcases pinfo with ⟨root, base, m⟩
    cases m with
    | zero =>
      obtain ⟨uT, hT₀Sort⟩ := hTSort (Or.inr ⟨root, base, rfl⟩)
      obtain ⟨_, P', hPRep, hTP⟩ :=
        ihWhnf.2 L hLw dep Γ ρ T₀' hΓ hρ hloc hTB hTRep ⟨.sort uT, hT₀Sort⟩
      have hTP' := hTP (.sort uT) hT₀Sort
      obtain ⟨D₀, B₀, rfl⟩ : ∃ D₀ B₀, P' = .forallE D₀ B₀ := by
        cases P with
        | pi _ _ _ | lamType _ _ _ => cases hPRep; exact ⟨_, _, rfl⟩
        | sort _ | nat _ | str _ | neutral _ _ | lam _ _ _ | unused => cases hIsPi
      exact (hpermAux D₀ B₀ uT hTP').elim
    | succ m' =>
      have hVP := hValPis root base (m' + 1) rfl
      cases T with
      | pi dT σT bT =>
        have hPeq := derives_whnf_pi hdWhnf
        subst hPeq
        obtain ⟨hNodesB, hBodyAt⟩ := hVP
        obtain ⟨D₀, B₀, rfl⟩ : ∃ D₀ B₀, T₀' = .forallE D₀ B₀ := by
          cases hTRep; exact ⟨_, _, rfl⟩
        obtain ⟨hm0Sort, hDomSort, hstepFn, _⟩ := hpermAux D₀ B₀ rfl
        have hPropD : prop = true → L.E[Γ] ⊢ D₀ : .sort .zero := fun hp => by
          obtain ⟨uD, hD₀Sort⟩ := hDomSort hp
          have hLguard := hL.mono (hfoot_guard hp)
          obtain ⟨hDB, D', hD'Rep, hDD'⟩ :=
            (ihDom hp).2.1 L hLdom dep Γ ρ D₀ B₀ hΓ hρ hloc hTB (Or.inl hTRep) ⟨uD, hD₀Sort⟩
          have hDD'' := hDD' uD hD₀Sort
          have hD'Prop : L.E[Γ] ⊢ D' : .sort .zero :=
            ihGuard hp hp L hLguard dep Γ ρ D' hΓ hρ hloc hDB hD'Rep ⟨uD, hDD''.right⟩
          have huD0 : uD = .zero :=
            TypeEq.sort_inj L.hE hΓ (Defeq.uniqTy L.hE hΓ hDD''.right hD'Prop)
          exact huD0 ▸ hD₀Sort
        have hstep := hstepFn hPropD
        have hσTB : σT.Below dep := by cases hTB with | pi h => exact h
        rcases hstep with ⟨p', hp'Rep, hp'Ty, hContFn⟩ | ⟨hAllAv, B₁, hB₀Wk, hB₁SortFn, hCont⟩
        · obtain ⟨hfvB, fv', hfv'Rep, hp'fv'⟩ :=
            (ihProj.2 L hLproj dep Γ ρ hΓ hρ hloc hsB).2 p' hp'Rep ⟨D₀, hp'Ty⟩
          have hp'fv'Eq := hp'fv' D₀ hp'Ty
          have hCont := hContFn fv' hp'fv'Eq
          cases m' with
          | zero =>
            obtain ⟨uT, hT₀Sort⟩ := hm0Sort rfl
            have ⟨⟨_, _⟩, ⟨uB, hB₀Sort⟩⟩ := Defeq.forallE_inv hT₀Sort
            have hB_fv_sort : L.E[Γ] ⊢ B₀.subst (Subst.id.extend fv') : .sort uB := by
              simpa [Expr.inst] using hB₀Sort.substitution (SubstWF.inst hΓ hp'fv'Eq.right)
            obtain ⟨hT'B, T₁', hT₁Rep, hBT₁⟩ :=
              (ihInst.2 L hLinst dep Γ ρ D₀ B₀ uT hΓ hρ hloc hTB hfvB hTRep hT₀Sort).1
                fv' hp'fv'Eq.right (Or.inl hfv'Rep)
            have hBT₁' := hBT₁ uB hB_fv_sort
            have hCont' := projFieldsPermAux_zero_congr hΓ hPostCongr hBT₁' hCont
            exact ihRest.2 L hLrest dep Γ ρ T₁' Post (some (root, base, 0)) hΓ hρ hloc hsB hT'B
              hsTyped hPostCongr (fun _ _ _ h => by cases h; trivial) hT₁Rep
              (fun _ => ⟨uB, hBT₁'.right⟩) ⟨by omega, hCont'⟩
          | succ m'' =>
            cases hNodesB with
            | @succ _ _ d₂ b₂ hndB hNodesB₂ =>
              obtain ⟨σT', rfl, hT'B, hT'Rep⟩ :=
                repC_inst_pi_next hLinst hTRep hndB hdInst hσTB hfvB
                  (Or.inl ⟨fv', hp'fv'Eq.right, hfv'Rep, rfl⟩)
              have hValPis' : ∀ r₀ b₀ m₀, some (root, base, m'' + 1) = some (r₀, b₀, m₀) →
                  ValHasPisAt L.nodes r₀ (b₀ + (f + 1)) m₀ (.pi d₂ σT' b₂) := by
                intro r₀ b₀ m₀ hEq; cases hEq
                exact ⟨hNodesB₂, by
                  have h1 : base + (f + 1) = (base + f) + 1 := by omega
                  rw [h1]; exact piBodyAt_step hBodyAt hndB⟩
              exact ihRest.2 L hLrest dep Γ ρ (B₀.subst (Subst.id.extend fv')) Post
                (some (root, base, m'' + 1)) hΓ hρ hloc hsB hT'B hsTyped hPostCongr hValPis' hT'Rep
                (fun h => by rcases h with h | ⟨_, _, h⟩ <;> cases h) ⟨by omega, hCont⟩
        · obtain ⟨s', st', hs'Rep, hs'Ty⟩ := hsTyped
          have hfvB : fv.Below dep := (ihProj.2 L hLproj dep Γ ρ hΓ hρ hloc hsB).1 s' hs'Rep ⟨st', hs'Ty⟩
          have hNodesAv : NodesAvoids L.nodes bT 0 := hAllAv bT hBodyAt
          have hav0 : Avoids W bT 0 := avoids_of_nodesAvoids hL hNodesAv
          cases m' with
          | zero =>
            obtain ⟨uT, hT₀Sort⟩ := hm0Sort rfl
            obtain ⟨uB₁, hB₁Sort⟩ := hB₁SortFn rfl
            obtain ⟨hT'B, T₁', hT₁Rep, hB₁T₁⟩ :=
              (ihInst.2 L hLinst dep Γ ρ D₀ B₀ uT hΓ hρ hloc hTB hfvB hTRep hT₀Sort).2
                dT σT bT rfl hav0 B₁ uB₁ hB₀Wk hB₁Sort
            have hCont' := projFieldsPermAux_zero_congr hΓ hPostCongr hB₁T₁ hCont
            exact ihRest.2 L hLrest dep Γ ρ T₁' Post (some (root, base, 0)) hΓ hρ hloc hsB hT'B
              ⟨s', st', hs'Rep, hs'Ty⟩ hPostCongr (fun _ _ _ h => by cases h; trivial)
              hT₁Rep (fun _ => ⟨uB₁, hB₁T₁.right⟩) ⟨by omega, hCont'⟩
          | succ m'' =>
            cases hNodesB with
            | @succ _ _ d₂ b₂ hndB hNodesB₂ =>
              obtain ⟨σT', rfl, hT'B, hT'Rep⟩ :=
                repC_inst_pi_next hLinst hTRep hndB hdInst hσTB hfvB (Or.inr ⟨hav0, hB₀Wk⟩)
              have hValPis' : ∀ r₀ b₀ m₀, some (root, base, m'' + 1) = some (r₀, b₀, m₀) →
                  ValHasPisAt L.nodes r₀ (b₀ + (f + 1)) m₀ (.pi d₂ σT' b₂) := by
                intro r₀ b₀ m₀ hEq; cases hEq
                exact ⟨hNodesB₂, by
                  have h1 : base + (f + 1) = (base + f) + 1 := by omega
                  rw [h1]; exact piBodyAt_step hBodyAt hndB⟩
              exact ihRest.2 L hLrest dep Γ ρ B₁ Post (some (root, base, m'' + 1))
                hΓ hρ hloc hsB hT'B ⟨s', st', hs'Rep, hs'Ty⟩ hPostCongr hValPis' hT'Rep
                (fun h => by rcases h with h | ⟨_, _, h⟩ <;> cases h) ⟨by omega, hCont⟩
      | sort _ | nat _ | str _ | neutral _ _ | lam _ _ _ | lamType _ _ _ | unused =>
        cases hVP

theorem sound_projFieldsAvoids {W : World} {g : GenContextC} {Δ : Ctx}
    {s : CVal} {n : Std.U32} {prop : Bool} {f i : Nat} {T P T' R : CVal}
    (hlt : f < i)
    (hdWhnf : Derives W Δ (.whnf T P))
    (ihWhnf : SoundnessMotive W g Δ (.whnf T P))
    (hIsPi : IsPi P)
    (hAv : PiAvoids W P)
    (hdInst : Derives W Δ (.inst P .unused T'))
    (ihInst : SoundnessMotive W g Δ (.inst P .unused T'))
    (ihRest : SoundnessMotive W g Δ (.projFields s n prop (f + 1) i T' R)) :
    SoundnessMotive W g Δ (.projFields s n prop f i T R) := by
  have hfoot_w : ∀ x, Form.inputNames W Δ (.whnf T P) x →
      Form.inputNames W Δ (.projFields s n prop f i T R) x := by
    intro x hx
    rcases hx with hx | hx
    · exact .inl hx
    · exact .inr (.inr (.inr hx))
  have hfoot_inst : ∀ x, Form.inputNames W Δ (.inst P .unused T') x →
      CFootprint W g (Form.inputNames W Δ (.projFields s n prop f i T R)) x := by
    intro x hx
    rcases hx with hx | hx | hx
    · exact .ofKey (.inl hx)
    · exact cFootprint_mono hfoot_w (ihWhnf.1 x hx)
    · cases hx
  have hfoot_rest : ∀ x, Form.inputNames W Δ (.projFields s n prop (f + 1) i T' R) x →
      CFootprint W g (Form.inputNames W Δ (.projFields s n prop f i T R)) x := by
    intro x hx
    rcases hx with hx | hx | rfl | hx
    · exact .ofKey (.inl hx)
    · exact .ofKey (.inr (.inl hx))
    · exact .ofKey (.inr (.inr (.inl rfl)))
    · exact cFootprint_bind hfoot_inst (ihInst.1 x hx)
  refine ⟨fun c hc => cFootprint_bind hfoot_rest (ihRest.1 c hc), ?_⟩
  intro L hL dep _ Γ ρ T₀' Post pis hΓ hρ hloc hsB hTB hsTyped hPostCongr hValPis hTRep hTSort hperm
  have hLw := hL.of_sub hfoot_w
  have hLinst := hL.mono hfoot_inst
  have hLrest := hL.mono hfoot_rest
  have hsubEq : i - f = (i - (f + 1)) + 1 := by omega
  have hpermAux : ProjFieldsPermAux W L Γ ρ s n prop Post pis ((i - (f + 1)) + 1) f T₀' :=
    hsubEq ▸ hperm.2
  cases pis with
  | none =>
    obtain ⟨uT, hT₀Sort⟩ := hTSort (Or.inl rfl)
    obtain ⟨hPB, P', hPRep, hTP⟩ :=
      ihWhnf.2 L hLw dep Γ ρ T₀' hΓ hρ hloc hTB hTRep ⟨.sort uT, hT₀Sort⟩
    have hTP' := hTP (.sort uT) hT₀Sort
    obtain ⟨D₀, B₀, rfl⟩ : ∃ D₀ B₀, P' = .forallE D₀ B₀ := by
      cases P with
      | pi _ _ _ | lamType _ _ _ => cases hPRep; exact ⟨_, _, rfl⟩
      | sort _ | nat _ | str _ | neutral _ _ | lam _ _ _ | unused => cases hIsPi
    obtain ⟨p', _, hp'Ty, hCont⟩ := hpermAux D₀ B₀ uT hTP'
    have ⟨⟨_, _⟩, ⟨uB, hB₀Sort⟩⟩ := Defeq.forallE_inv hTP'.right
    obtain ⟨hT'B, T₁', hT₁Rep, hBT₁⟩ :=
      (ihInst.2 L hLinst dep Γ ρ D₀ B₀ uT hΓ hρ hloc hPB .unused hPRep hTP'.right).1
        p' hp'Ty (Or.inr ⟨rfl, hAv⟩)
    have hB_p_sort : L.E[Γ] ⊢ B₀.subst (Subst.id.extend p') : .sort uB := by
      simpa [Expr.inst] using hB₀Sort.substitution (SubstWF.inst hΓ hp'Ty)
    have hBT₁' := hBT₁ uB hB_p_sort
    have hCont' := projFieldsPermAux_none_congr hΓ hPostCongr hBT₁' hCont
    exact ihRest.2 L hLrest dep Γ ρ T₁' Post none hΓ hρ hloc hsB hT'B hsTyped hPostCongr
      (fun _ _ _ h => by cases h) hT₁Rep (fun _ => ⟨uB, hBT₁'.right⟩) ⟨by omega, hCont'⟩
  | some pinfo =>
    rcases pinfo with ⟨root, base, m⟩
    cases m with
    | zero =>
      obtain ⟨uT, hT₀Sort⟩ := hTSort (Or.inr ⟨root, base, rfl⟩)
      obtain ⟨_, P', hPRep, hTP⟩ :=
        ihWhnf.2 L hLw dep Γ ρ T₀' hΓ hρ hloc hTB hTRep ⟨.sort uT, hT₀Sort⟩
      have hTP' := hTP (.sort uT) hT₀Sort
      obtain ⟨D₀, B₀, rfl⟩ : ∃ D₀ B₀, P' = .forallE D₀ B₀ := by
        cases P with
        | pi _ _ _ | lamType _ _ _ => cases hPRep; exact ⟨_, _, rfl⟩
        | sort _ | nat _ | str _ | neutral _ _ | lam _ _ _ | unused => cases hIsPi
      exact (hpermAux D₀ B₀ uT hTP').elim
    | succ m' =>
      have hVP := hValPis root base (m' + 1) rfl
      cases T with
      | pi dT σT bT =>
        have hPeq := derives_whnf_pi hdWhnf
        subst hPeq
        obtain ⟨hNodesB, hBodyAt⟩ := hVP
        obtain ⟨D₀, B₀, rfl⟩ : ∃ D₀ B₀, T₀' = .forallE D₀ B₀ := by
          cases hTRep; exact ⟨_, _, rfl⟩
        have hNodesAv : NodesAvoids L.nodes bT 0 := nodesAvoids_of_avoids hL hAv
        obtain ⟨hm0Sort, _, _, hAvFn⟩ := hpermAux D₀ B₀ rfl
        obtain ⟨B₁, hB₀Wk, hB₁SortFn, hCont⟩ := hAvFn ⟨bT, hBodyAt, hNodesAv⟩
        have hσTB : σT.Below dep := by cases hTB with | pi h => exact h
        cases m' with
        | zero =>
          obtain ⟨uT, hT₀Sort⟩ := hm0Sort rfl
          obtain ⟨uB₁, hB₁Sort⟩ := hB₁SortFn rfl
          obtain ⟨hT'B, T₁', hT₁Rep, hB₁T₁⟩ :=
            (ihInst.2 L hLinst dep Γ ρ D₀ B₀ uT hΓ hρ hloc hTB .unused hTRep hT₀Sort).2
              dT σT bT rfl hAv B₁ uB₁ hB₀Wk hB₁Sort
          have hCont' := projFieldsPermAux_zero_congr hΓ hPostCongr hB₁T₁ hCont
          exact ihRest.2 L hLrest dep Γ ρ T₁' Post (some (root, base, 0)) hΓ hρ hloc hsB hT'B
            hsTyped hPostCongr (fun _ _ _ h => by cases h; trivial) hT₁Rep
            (fun _ => ⟨uB₁, hB₁T₁.right⟩) ⟨by omega, hCont'⟩
        | succ m'' =>
          cases hNodesB with
          | @succ _ _ d₂ b₂ hndB hNodesB₂ =>
            obtain ⟨σT', rfl, hT'B, hT'Rep⟩ :=
              repC_inst_pi_next hLinst hTRep hndB hdInst hσTB .unused (Or.inr ⟨hAv, hB₀Wk⟩)
            have hValPis' : ∀ r₀ b₀ m₀, some (root, base, m'' + 1) = some (r₀, b₀, m₀) →
                ValHasPisAt L.nodes r₀ (b₀ + (f + 1)) m₀ (.pi d₂ σT' b₂) := by
              intro r₀ b₀ m₀ hEq; cases hEq
              exact ⟨hNodesB₂, by
                have h1 : base + (f + 1) = (base + f) + 1 := by omega
                rw [h1]; exact piBodyAt_step hBodyAt hndB⟩
            exact ihRest.2 L hLrest dep Γ ρ B₁ Post (some (root, base, m'' + 1))
              hΓ hρ hloc hsB hT'B hsTyped hPostCongr hValPis' hT'Rep
              (fun h => by rcases h with h | ⟨_, _, h⟩ <;> cases h) ⟨by omega, hCont⟩
      | sort _ | nat _ | str _ | neutral _ _ | lam _ _ _ | lamType _ _ _ | unused =>
        cases hVP

/-! ### 4. Telescope Tail Pi (`tailPi`) and Exact `constType` + `instMany` Extraction -/

/-- Suffix Π-type of `Θ : Ctx ζ ℓ a b` starting at position `p` (`a ≤ p ≤ b`), avoiding
`Tele.split`/`castEnd` boilerplate. -/
private def tailPi {ζ : Sigs} {ℓ a b : Nat} (Θ : Metalean.Ctx ζ ℓ a b) (ret : Expr ζ ℓ b) :
    (p : Nat) → a ≤ p → p ≤ b → Expr ζ ℓ p :=
  fun p hap hpb =>
    if h : p < b then
      .forallE (Θ.entry hap h) (tailPi Θ ret (p + 1) (by omega) (by omega))
    else
      (show b = p by omega) ▸ ret
termination_by p => b - p

private theorem tailPi_end {ζ : Sigs} {ℓ a b : Nat} (Θ : Metalean.Ctx ζ ℓ a b)
    (ret : Expr ζ ℓ b) : tailPi Θ ret b Θ.le (Nat.le_refl b) = ret := by
  unfold tailPi; simp

private theorem tailPi_step {ζ : Sigs} {ℓ a b : Nat} (Θ : Metalean.Ctx ζ ℓ a b)
    (ret : Expr ζ ℓ b) {p : Nat} (hap : a ≤ p) (hpb : p < b) :
    tailPi Θ ret p hap (by omega) =
      .forallE (Θ.entry hap hpb) (tailPi Θ ret (p + 1) (by omega) (by omega)) := by
  conv_lhs => unfold tailPi
  simp [hpb]

private theorem tailPi_snoc_eq {ζ : Sigs} {ℓ a n : Nat} (Θ₀ : Metalean.Ctx ζ ℓ a n)
    (t : Expr ζ ℓ n) (ret : Expr ζ ℓ (n + 1)) {p : Nat} (hap : a ≤ p) (hpn : p ≤ n) :
    tailPi (Θ₀.snoc t) ret p hap (by omega) = tailPi Θ₀ (.forallE t ret) p hap hpn := by
  by_cases hlt : p < n
  · rw [tailPi_step (Θ₀.snoc t) ret hap (by omega),
        tailPi_step Θ₀ (.forallE t ret) hap hlt]
    rw [Ctx.entry_snoc_of_lt Θ₀ t hap (by omega) hlt]
    rw [tailPi_snoc_eq Θ₀ t ret (by omega) (by omega)]
  · rcases (show p = n by omega) with rfl
    rw [tailPi_step (Θ₀.snoc t) ret hap (Nat.lt_succ_self p), tailPi_end, tailPi_end,
      Ctx.entry_snoc_self]
termination_by n - p

private theorem tailPi_eq_pi {ζ : Sigs} {ℓ a b : Nat} (Θ : Metalean.Ctx ζ ℓ a b)
    (ret : Expr ζ ℓ b) : tailPi Θ ret a (Nat.le_refl a) Θ.le = Θ.pi ret := by
  induction Θ with
  | nil => exact tailPi_end .nil ret
  | snoc Θ₀ t ih =>
    rw [tailPi_snoc_eq Θ₀ t ret (Nat.le_refl a) Θ₀.le, ih]
    rfl

private theorem tailPi_instL {ζ : Sigs} {ℓ₁ ℓ₂ a b : Nat} (ls : Param ℓ₁ → Level ℓ₂)
    (Θ : Metalean.Ctx ζ ℓ₁ a b) (ret : Expr ζ ℓ₁ b) {p : Nat} (hap : a ≤ p) (hpb : p ≤ b) :
    (tailPi Θ ret p hap hpb){ls} = tailPi (Θ{ls}) (ret{ls}) p hap hpb := by
  by_cases hlt : p < b
  · rw [tailPi_step Θ ret hap hlt, tailPi_step (Θ{ls}) (ret{ls}) hap hlt]
    change Expr.forallE ((Θ.entry hap hlt){ls}) ((tailPi Θ ret (p + 1) (by omega) (by omega)){ls}) = _
    rw [tailPi_instL ls Θ ret (by omega) (by omega), Ctx.entry_instL]
  · have heq : p = b := by omega
    subst heq
    rw [tailPi_end, tailPi_end]
termination_by b - p

private theorem tailPi_mentions_false {ζ : Sigs} {ℓ a b : Nat} (Θ : Metalean.Ctx ζ ℓ a b)
    (ret : Expr ζ ℓ b) {p : Nat} (hap : a ≤ p) (hpb : p ≤ b) (v : Var p)
    (hΘ : ∀ k (hpk : p ≤ k) (hkb : k < b),
      (Θ.entry (p := k) (by omega) hkb).mentions ⟨v.val, by have := v.isLt; omega⟩ = false)
    (hret : ret.mentions ⟨v.val, by have := v.isLt; omega⟩ = false) :
    (tailPi Θ ret p hap hpb).mentions v = false := by
  by_cases hlt : p < b
  · rw [tailPi_step Θ ret hap hlt]
    simp only [Expr.mentions, Bool.or_eq_false_iff]
    refine ⟨?_, tailPi_mentions_false Θ ret (by omega) (by omega) v.castSucc
      (fun k hpk hkb => hΘ k (by omega) hkb) hret⟩
    simpa using hΘ p (Nat.le_refl p) hlt
  · have heq : p = b := by omega
    subst heq
    rw [tailPi_end]; exact hret
termination_by b - p

private theorem subst_extend_wk_of_not_mentions {ζ : Sigs} {ℓ p n : Nat}
    (e : Expr ζ ℓ (p + 1)) (hm : e.mentions (Fin.last p) = false)
    (sub : Subst ζ ℓ p n) (dummy : Expr ζ ℓ n) :
    e.subst sub.lift = (e.subst (sub.extend dummy)).wk := by
  rw [Expr.wk, Expr.wkFrom, Expr.subst_rename]
  apply Expr.subst_eq_of_agrees_on_mentions
  intro w hw
  cases w using Fin.lastCases with
  | last => rw [hm] at hw; cases hw
  | cast u => simp [Subst.lift_castSucc, Subst.rename, Subst.extend_castSucc, Expr.wk, Expr.wkFrom]

private theorem tailPi_append_right {ζ : Sigs} {ℓ a p b : Nat}
    (Θ₁ : Metalean.Ctx ζ ℓ a p) (Θ₂ : Metalean.Ctx ζ ℓ p b) (ret : Expr ζ ℓ b)
    {q : Nat} (hpq : p ≤ q) (hqb : q ≤ b) :
    tailPi (Θ₁ ++ Θ₂) ret q (Nat.le_trans Θ₁.le hpq) hqb = tailPi Θ₂ ret q hpq hqb := by
  by_cases hlt : q < b
  · rw [tailPi_step (Θ₁ ++ Θ₂) ret (Nat.le_trans Θ₁.le hpq) hlt, tailPi_step Θ₂ ret hpq hlt,
      Ctx.entry_append_right Θ₁ Θ₂ (Nat.le_trans Θ₁.le hpq) hpq hlt,
      tailPi_append_right Θ₁ Θ₂ ret (by omega) (by omega)]
  · rcases (show q = b by omega) with rfl
    rw [tailPi_end, tailPi_end]
termination_by b - q

private theorem tele_castEnd_append_aux {F : Nat → Type _} {a b c c' : Nat}
    (h : c = c') (t1 : Tele F a b) (t2 : Tele F b c) :
    (t1 ++ t2).castEnd h = t1 ++ t2.castEnd h := by
  subst h; rfl

private theorem instMany_pi_cons {W : World} {Δ : Ctx} {d b : Std.U32}
    {σ : CEnv} {a T : CVal} {rest : List CVal}
    (h : Derives W Δ (.instMany (.pi d σ b) (a :: rest) T)) :
    ∃ U, Derives W Δ (.eval (σ.push a) b U) ∧ Derives W Δ (.instMany U rest T) := by
  cases h with
  | instManyCons hwh _ hinst hrest =>
    obtain rfl := derives_whnf_pi hwh
    cases hinst with
    | instPi hev => exact ⟨_, hev, hrest⟩

private theorem instMany_pi_steps {W : World} {g : GenContextC} {K : Std.U32 → Prop}
    {L : LogicalWorld} (hL : WorldAgreesC W g K L) {Δ : Ctx}
    {cd : DeclInfo} {hnd : cd.params.Nodup}
    {k₁ k₂ n : Nat} {Γ : Metalean.Ctx L.ζ L.ps.length 0 n} {ρ : VarMap L.ζ L.ps.length n}
    {Θ : Metalean.Ctx L.ζ cd.params.length 0 (k₁ + k₂)} {ret : Expr L.ζ cd.params.length (k₁ + k₂)}
    {T1 : CVal} {pargs : List CVal} {pargs' : List (Expr L.ζ L.ps.length n)}
    (hpLen : pargs.length = k₁)
    (hpRep : List.Forall₂ (RepC W L Γ ρ) pargs pargs')
    (hk₂ : 0 < k₂) (lsFun : Param cd.params.length → Level L.ps.length) :
    let psSub : Subst L.ζ L.ps.length k₁ n := fun v => pargs'[v.val]'(by
      have := List.Forall₂.length_eq hpRep; omega)
    ∀ (p : Nat) (hp : p ≤ k₁)
        (xs : List CVal) (xs' : List (Expr L.ζ L.ps.length n))
        (T_cur : CVal) (e_cur : Std.U32)
        (Ξ_cur : Leap.EndStatement.LocalContext L.ζ cd.params.length p p)
        (σ_cur : CEnv) (sub_cur : Subst L.ζ L.ps.length p n) (vals_cur : Fin p → CVal),
        (hxsLen : xs.length = k₁ - p) →
        (hxsRep : List.Forall₂ (RepC W L Γ ρ) xs xs') →
        (∀ j (hj : j < xs'.length), ∃ U, L.E[Γ] ⊢ xs'[j]'hj : U) →
        (∀ j (hj : j < p), sub_cur ⟨j, hj⟩ = pargs'[j]'(by have := List.Forall₂.length_eq hpRep; omega)) →
        (∀ j (hj : j < xs'.length), xs'[j]'hj = pargs'[p + j]'(by
          have := List.Forall₂.length_eq hpRep; have := List.Forall₂.length_eq hxsRep; omega)) →
        Metalean.Checker.Value.EnvTyped L.E Γ sub_cur →
        SubstDenotesC cd.params L.ps σ_cur.subst lsFun →
        (∀ j v, σ_cur.cell j = some v → j < p) →
        (∀ i (hi : i < p), ¬ Avoids W e_cur i → σ_cur.cell i = some (vals_cur ⟨i, hi⟩)) →
        (∀ i (hi : i < p), RepC W L Γ ρ (vals_cur ⟨i, hi⟩) (sub_cur ⟨p - 1 - i, by omega⟩)) →
        (p = 0 → e_cur = cd.ty) →
        (∀ q, p = q + 1 → PiBodyAt L.nodes cd.ty q e_cur) →
        ExprDenotes L.E .all L.B L.nodes L.srcLevels cd.params hnd Ξ_cur (fun _ => none)
          e_cur (tailPi Θ ret p (Nat.zero_le p) (by omega)) →
        ExprProjTeleOK L.E L.B L.nodes e_cur (tailPi Θ ret p (Nat.zero_le p) (by omega)) →
        Derives W Δ (.eval σ_cur e_cur T_cur) →
        Derives W Δ (.instMany T_cur xs T1) →
        ValHasPisAt L.nodes cd.ty k₁ k₂ T1 ∧
        RepC W L Γ ρ T1 ((tailPi (Θ{lsFun}) (ret{lsFun}) k₁ (Nat.zero_le k₁) (by omega)).subst psSub) := by
  intro psSub p hp xs
  induction xs generalizing p with
  | nil =>
    intro xs' T_cur e_cur Ξ_cur σ_cur sub_cur vals_cur hxsLen hxsRep _ hsubEq _
      hET hSD hcb hcell hrep hp0 hpb hdenC hptC hevC hdIM_cur
    rcases (show p = k₁ by simp at hxsLen; omega) with rfl
    generalize hfIM : Form.instMany T_cur List.nil T1 = fIM at hdIM_cur
    cases hdIM_cur with
    | instManyNil =>
      cases hfIM
      have hsubFun : sub_cur = psSub := funext fun v => hsubEq v.val v.isLt
      subst hsubFun
      rw [tailPi_step Θ ret (Nat.zero_le p) (by omega)] at hdenC hptC
      obtain ⟨d_nd, b_nd, hndP, hdDen, hbDen⟩ := exprDenotes_pi_node hdenC
      obtain ⟨hdpt, hbpt⟩ := exprProjTeleOK_pi_inv hndP hptC
      have hφ' : Leap.EndStatement.liftFree (n := p) (fun _ => (none : Option (Var p))) =
          (fun _ => (none : Option (Var (p + 1)))) := by
        funext x; simp [Leap.EndStatement.liftFree]
      rw [hφ'] at hbDen
      obtain ⟨σ_cur', rfl, hndW, hAgree, hRes⟩ := derives_eval_pi_L hL hndP hevC
      have hNodesB : NodesHasPis L.nodes (k₂ - 1) b_nd := by
        have h1 : NodesHasPis L.nodes k₂ e_cur := by
          have hden' : ExprDenotes L.E .all L.B L.nodes L.srcLevels cd.params hnd Ξ_cur (fun _ => none)
              e_cur (tailPi Θ ret p (Nat.zero_le p) (by omega)) := by
            rw [tailPi_step Θ ret (Nat.zero_le p) (by omega)]
            exact .pi hndP hdDen (by rwa [hφ'])
          have hsplit : (Tele.split (Nat.zero_le p) k₂ Θ).1 ++ (Tele.split (Nat.zero_le p) k₂ Θ).2 = Θ :=
            Tele.append_split (Nat.zero_le p) Θ
          rw [← hsplit] at hden'
          rw [tailPi_append_right _ _ _ (Nat.le_refl p), tailPi_eq_pi] at hden'
          simpa using exprDenotes_nodesHasPis_of_pi _ _ hden'
        cases h1 with
        | zero => omega
        | succ hndP'' hB => rw [hndP] at hndP''; cases hndP''; exact hB
      have hBodyAt : PiBodyAt L.nodes cd.ty p b_nd := by
        cases p with
        | zero =>
          have heq := hp0 rfl
          subst heq; exact .zero hndP
        | succ q =>
          exact piBodyAt_step (hpb q rfl) hndP
      have hValPis : ValHasPisAt L.nodes cd.ty p k₂ (.pi d_nd σ_cur' b_nd) := by
        cases hk₂Eq : k₂ with
        | zero => omega
        | succ k₂' =>
          have hsub : k₂ - 1 = k₂' := by omega
          exact ⟨hsub ▸ hNodesB, hBodyAt⟩
      refine ⟨hValPis, ?_⟩
      rw [← tailPi_instL lsFun Θ ret (Nat.zero_le p) (by omega),
          tailPi_step Θ ret (Nat.zero_le p) (by omega)]
      have hs' : SubstDenotesC cd.params L.ps σ_cur'.subst lsFun := by
        have hsubEq : σ_cur'.subst = σ_cur.subst := by
          simp only [CEnv.subst, hRes.1]
        rwa [hsubEq]
      have hcb' : ∀ j v, σ_cur'.cell j = some v → j < p :=
        fun j v hj => hcb j v (hRes.2 j v hj)
      have hcell' : ∀ i (hi : i < p), (¬ Avoids W d_nd i ∨ ¬ Avoids W b_nd (i + 1)) →
          σ_cur'.cell i = some (vals_cur ⟨i, hi⟩) := by
        intro i hi hnav
        have hnav_e : ¬ Avoids W e_cur i := fun hav => by
          cases hav with
          | pi hw hd hb =>
            rw [hndW] at hw; cases hw
            rcases hnav with h | h
            · exact h hd
            · exact h hb
          | bound hw _ | free hw | sort hw | const hw | nat hw | str hw | app hw _ _
          | lam hw _ _ | letE hw _ _ _ | proj hw _ => rw [hndW] at hw; cases hw
        rw [← hAgree.2 i hnav_e]; exact hcell i hi hnav_e
      exact RepC.pi vals_cur hs' hET FreeMapSound.empty hcb' hcell' (fun i hi _ => hrep i hi)
        hdDen hdpt (by rwa [hφ']) hbpt
    | _ => cases hfIM
  | cons a rest ih =>
    intro xs' T_cur e_cur Ξ_cur σ_cur sub_cur vals_cur hxsLen hxsRep hxsTy hsubEq hxsEq
      hET hSD hcb hcell hrep hp0 hpb hdenC hptC hevC hdIM_cur
    cases hxsRep with
    | cons haRep hrestRep =>
      rename_i a' rest'
      have hplt : p < k₁ := by simp at hxsLen; omega
      rw [tailPi_step Θ ret (Nat.zero_le p) (by omega)] at hdenC hptC
      obtain ⟨d_nd, b_nd, hndP, hdDen, hbDen⟩ := exprDenotes_pi_node hdenC
      obtain ⟨hdpt, hbpt⟩ := exprProjTeleOK_pi_inv hndP hptC
      have hφ' : Leap.EndStatement.liftFree (n := p) (fun _ => (none : Option (Var p))) =
          (fun _ => (none : Option (Var (p + 1)))) := by
        funext x; simp [Leap.EndStatement.liftFree]
      rw [hφ'] at hbDen
      obtain ⟨σ_cur', rfl, hndW, hAgree, hRes⟩ := derives_eval_pi_L hL hndP hevC
      obtain ⟨_, hevNext, hrestIM⟩ := instMany_pi_cons hdIM_cur
      let sub_next : Subst L.ζ L.ps.length (p + 1) n := sub_cur.extend a'
      let vals_next : Fin (p + 1) → CVal := fun i =>
        if h0 : i.val = 0 then a else vals_cur ⟨i.val - 1, by omega⟩
      have hET_next : Metalean.Checker.Value.EnvTyped L.E Γ sub_next := fun v => by
        cases v using Fin.lastCases with
        | last =>
          have h0 := hxsTy 0 (by simp)
          simpa [sub_next] using h0
        | cast w => simpa [sub_next] using hET w
      have hpb_next : ∀ q, p + 1 = q + 1 → PiBodyAt L.nodes cd.ty q b_nd := by
        intro q hq
        rcases (show q = p by omega) with rfl
        cases q with
        | zero => rw [← hp0 rfl]; exact .zero hndP
        | succ p' => exact piBodyAt_step (hpb p' rfl) hndP
      have hsubEq_next : ∀ j (hj : j < p + 1),
          sub_next ⟨j, hj⟩ = pargs'[j]'(by have := List.Forall₂.length_eq hpRep; omega) := by
        intro j hj
        by_cases hjp : j < p
        · have hcs : (⟨j, hj⟩ : Var (p + 1)) = Fin.castSucc ⟨j, hjp⟩ := Fin.ext rfl
          rw [hcs]; simp only [sub_next, Subst.extend_castSucc]; exact hsubEq j hjp
        · rcases (show j = p by omega) with rfl
          have hlast : (⟨j, hj⟩ : Var (j + 1)) = Fin.last j := Fin.ext rfl
          rw [hlast]; simp only [sub_next, Subst.extend_last]
          have h0 := hxsEq 0 (by simp)
          simpa using h0
      have hcell_next : ∀ i (hi : i < p + 1), ¬ Avoids W b_nd i →
          (σ_cur'.push a).cell i = some (vals_next ⟨i, hi⟩) := by
        intro i hi hnav
        cases i with
        | zero => simp [vals_next, CEnv.push, CEnv.cell, CEnv.cells]
        | succ j =>
          have hnav_e : ¬ Avoids W e_cur j := fun hav => by
            cases hav with
            | pi hw _ hb => rw [hndW] at hw; cases hw; exact hnav hb
            | bound hw _ | free hw | sort hw | const hw | nat hw | str hw | app hw _ _
            | lam hw _ _ | letE hw _ _ _ | proj hw _ => rw [hndW] at hw; cases hw
          have hpush : (σ_cur'.push a).cell (j + 1) = σ_cur'.cell j := by
            cases σ_cur'; simp [CEnv.push, CEnv.cell, CEnv.cells]
          rw [hpush, ← hAgree.2 j hnav_e]
          simp only [vals_next, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
            Nat.add_sub_cancel]
          exact hcell j (by omega) hnav_e
      have hSD_next : SubstDenotesC cd.params L.ps (σ_cur'.push a).subst lsFun := by
        have hsubEq' : (σ_cur'.push a).subst = σ_cur.subst := by
          have h1 : (σ_cur'.push a).substOpt = σ_cur'.substOpt := by cases σ_cur'; rfl
          simp only [CEnv.subst, h1, hRes.1]
        rwa [hsubEq']
      exact ih (p + 1) (by omega) rest' _ b_nd (Ξ_cur.snocVar _) (σ_cur'.push a)
        sub_next vals_next (by simp at hxsLen; omega) hrestRep
        (fun j hj => hxsTy (j + 1) (by simp; omega))
        hsubEq_next
        (fun j hj => by
          have h1 := hxsEq (j + 1) (by simp; omega)
          have h2 : p + (j + 1) = (p + 1) + j := by omega
          simpa [h2] using h1)
        hET_next hSD_next
        (fun j v hj => by
          cases j with
          | zero => omega
          | succ j' =>
            simp only [CEnv.push, CEnv.cell, CEnv.cells, List.getElem?_cons_succ] at hj
            have := hcb j' v (hRes.2 j' v hj); omega)
        hcell_next
        (fun i hi => by
          cases i with
          | zero =>
            have hlast : (⟨p + 1 - 1 - 0, by omega⟩ : Var (p + 1)) = Fin.last p := Fin.ext (by simp)
            rw [hlast]
            simp only [vals_next, ↓reduceDIte, sub_next, Subst.extend_last]
            exact haRep
          | succ j =>
            have hcs : (⟨p + 1 - 1 - (j + 1), by omega⟩ : Var (p + 1)) =
                Fin.castSucc ⟨p - 1 - j, by omega⟩ := Fin.ext (by simp; omega)
            rw [hcs]
            simp only [vals_next, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
              Nat.add_sub_cancel, sub_next, Subst.extend_castSucc]
            exact hrep j (by omega))
        (fun h => by omega) hpb_next hbDen hbpt hevNext hrestIM

/-- Peel `pargs` through `constType` + `instMany` when the constructor's type is syntactically
`((params ++ srcFields).pi ret)`: yields BOTH `ValHasPisAt L.nodes cd.ty k₁ k₂ T1` AND
(when `k₂ > 0`) exact syntactic `RepC W L Γ β T1 ((tailPi ... k₁).subst ps_raw)`. -/
private theorem derives_constType_instMany_pi {W : World} {g : GenContextC} {K : Std.U32 → Prop}
    {L : LogicalWorld} (hL : WorldAgreesC W g K L) {Δ : Ctx}
    {ctor : Std.U32} {cd : DeclInfo} {hnd : cd.params.Nodup}
    {us : List Lvl} {ls_L : List (Level L.ps.length)}
    {k₁ k₂ n : Nat} {Γ : Metalean.Ctx L.ζ L.ps.length 0 n} {ρ : VarMap L.ζ L.ps.length n}
    {Θ : Metalean.Ctx L.ζ cd.params.length 0 (k₁ + k₂)} {ret : Expr L.ζ cd.params.length (k₁ + k₂)}
    {T0 T1 : CVal} {pargs : List CVal} {pargs' : List (Expr L.ζ L.ps.length n)}
    (hdecl : W.decl ctor = some cd)
    (hls : List.Forall₂ (LvlDenotes L.ps) us ls_L)
    (hden : ExprDenotes L.E .all L.B L.nodes L.srcLevels cd.params hnd .nil (fun _ => none) cd.ty (Θ.pi ret))
    (hpt : ExprProjTeleOK L.E L.B L.nodes cd.ty (Θ.pi ret))
    (hdCT : Derives W Δ (.constType ctor us T0))
    (hdIM : Derives W Δ (.instMany T0 pargs T1))
    (hpLen : pargs.length = k₁)
    (hpRep : List.Forall₂ (RepC W L Γ ρ) pargs pargs')
    (hpTy : ∀ j (hj : j < pargs'.length), ∃ U, L.E[Γ] ⊢ pargs'[j]'hj : U)
    (hk₂ : 0 < k₂) :
    ∀ (hlenLs : ls_L.length = cd.params.length),
    let lsFun : Param cd.params.length → Level L.ps.length := fun i => ls_L[i.val]'(by omega)
    let psSub : Subst L.ζ L.ps.length k₁ n := fun v => pargs'[v.val]'(by
      have := List.Forall₂.length_eq hpRep; omega)
    ValHasPisAt L.nodes cd.ty k₁ k₂ T1 ∧
    RepC W L Γ ρ T1 ((tailPi (Θ{lsFun}) (ret{lsFun}) k₁ (Nat.zero_le k₁) (by omega)).subst psSub) := by
  intro hlenLs lsFun psSub
  cases hdCT with
  | constType hdecl' hplen hroot hev0 =>
    rw [hdecl] at hdecl'; cases hdecl'
    rename_i σ₀
    have hSubDen : SubstDenotesC cd.params L.ps σ₀.subst lsFun := by
      have hrep := CEnvRepOn.of_isRoot (W := W) (L := L) (Γ := Γ) (ρ := ρ) hnd hroot hlenLs hls (fun _ => True)
      exact hrep.1
    exact instMany_pi_steps (Θ := Θ) (ret := ret) (hnd := hnd) hL hpLen hpRep hk₂ lsFun 0 (Nat.zero_le k₁) pargs pargs' T0 cd.ty .nil σ₀ Fin.elim0 Fin.elim0
      (by omega) hpRep hpTy (fun _ hi => by omega) (fun j hj => by simp)
      (fun v => v.elim0) hSubDen
      (fun j v hj => by
        cases σ₀ with | mk s cs =>
        have hnil : cs = [] := hroot.1
        subst hnil; simp [CEnv.cell, CEnv.cells] at hj)
      (fun _ hi _ => by omega) (fun _ hi => by omega)
      (fun _ => rfl) (fun _ h => by omega)
      (by rw [tailPi_eq_pi]; exact hden) (by rw [tailPi_eq_pi]; exact hpt) hev0 hdIM

/-! ### 5. `sound_projType` (`Derives.projType` → `MotiveProjType`) -/

private theorem valHasPisAt_succ_elim {nodes : Nat → Option expr_ast.Node} {root : Std.U32} {base m' : Nat} {T : CVal}
    (h : ValHasPisAt nodes root base (m' + 1) T) :
    ∃ d σ b, T = .pi d σ b ∧ NodesHasPis nodes m' b ∧ PiBodyAt nodes root base b := by
  cases T with
  | pi d σ b => exact ⟨d, σ, b, rfl, h.1, h.2⟩
  | sort _ | nat _ | str _ | neutral _ _ | lam _ _ _ | lamType _ _ _ | unused => cases h

/-- Pure-`Derives` preservation of `ValHasPisAt` along `projFields` when `i - f < m`. -/
private theorem derives_projFields_valHasPisAt {W : World} {g : GenContextC} {K : Std.U32 → Prop}
    {L : LogicalWorld} (hL : WorldAgreesC W g K L) {Δ : Ctx}
    {s : CVal} {n : Std.U32} {prop : Bool} {f i : Nat} {T R : CVal}
    (hdPF : Derives W Δ (.projFields s n prop f i T R)) :
    ∀ {root : Std.U32} {base m : Nat},
      ValHasPisAt L.nodes root (base + f) m T →
      i - f < m →
      ∃ d₂ σ₂ b₂, R = .pi d₂ σ₂ b₂ := by
  generalize hform : Form.projFields s n prop f i T R = form at hdPF
  induction hdPF generalizing f T R with
  | projFieldsDone =>
    cases hform
    intro root base m hVP hlt
    cases m with
    | zero => omega
    | succ m' =>
      obtain ⟨d₂, σ₂, b₂, hTeq, _, _⟩ := valHasPisAt_succ_elim hVP
      exact ⟨d₂, σ₂, b₂, hTeq⟩
  | projFieldsUses hlt hwh _ _ _ _ hinst _ _ _ _ _ _ ihRest =>
    cases hform
    intro root base m hVP hm
    cases m with
    | zero => omega
    | succ m' =>
      cases m' with
      | zero => omega
      | succ m'' =>
        obtain ⟨dT, σT, bT, hTeq, hNodes, hBody⟩ := valHasPisAt_succ_elim hVP
        subst hTeq
        have hPeq := derives_whnf_pi hwh
        subst hPeq
        cases hNodes with
        | @succ _ _ d₂ b₂ hndB hNodes₂ =>
          generalize hfi : Form.inst (.pi dT σT bT) _ _ = fi at hinst
          cases hinst with
          | instPi hev =>
            cases hfi
            obtain ⟨σT', rfl, _⟩ := derives_eval_pi_L hL hndB hev
            exact ihRest rfl
              (show ValHasPisAt L.nodes root _ (m'' + 1) (.pi d₂ σT' b₂) from
                ⟨hNodes₂, by rw [← Nat.add_assoc]; exact piBodyAt_step hBody hndB⟩)
              (by omega)
          | _ => cases hfi
  | projFieldsAvoids hlt hwh _ _ hinst _ _ _ ihRest =>
    cases hform
    intro root base m hVP hm
    cases m with
    | zero => omega
    | succ m' =>
      cases m' with
      | zero => omega
      | succ m'' =>
        obtain ⟨dT, σT, bT, hTeq, hNodes, hBody⟩ := valHasPisAt_succ_elim hVP
        subst hTeq
        have hPeq := derives_whnf_pi hwh
        subst hPeq
        cases hNodes with
        | @succ _ _ d₂ b₂ hndB hNodes₂ =>
          generalize hfi : Form.inst (.pi dT σT bT) _ _ = fi at hinst
          cases hinst with
          | instPi hev =>
            cases hfi
            obtain ⟨σT', rfl, _⟩ := derives_eval_pi_L hL hndB hev
            exact ihRest rfl
              (show ValHasPisAt L.nodes root _ (m'' + 1) (.pi d₂ σT' b₂) from
                ⟨hNodes₂, by rw [← Nat.add_assoc]; exact piBodyAt_step hBody hndB⟩)
              (by omega)
          | _ => cases hfi
  | _ => cases hform

private theorem ren_lift_injective {m₁ m₂ : Nat} {r : Ren m₁ m₂}
    (hinj : Function.Injective r) : Function.Injective r.lift := by
  intro a b h
  cases a using Fin.lastCases with
  | last =>
    cases b using Fin.lastCases with
    | last => rfl
    | cast y =>
      rw [Ren.lift_last, Ren.lift_castSucc] at h
      have := congrArg Fin.val h; simp at this; omega
  | cast x =>
    cases b using Fin.lastCases with
    | last =>
      rw [Ren.lift_castSucc, Ren.lift_last] at h
      have := congrArg Fin.val h; simp at this; omega
    | cast y =>
      rw [Ren.lift_castSucc, Ren.lift_castSucc] at h
      exact congrArg Fin.castSucc (hinj (Fin.castSucc_injective _ h))

private theorem mentions_rename_inj {ζ : Sigs} {ℓ m₁ m₂ : Nat}
    (e : Expr ζ ℓ m₁) (r : Ren m₁ m₂) (hinj : Function.Injective r) :
    (∀ v : Var m₁, (e.rename r).mentions (r v) = e.mentions v) ∧
    (∀ w : Var m₂, (∀ v : Var m₁, r v ≠ w) → (e.rename r).mentions w = false) := by
  induction e generalizing m₂ with
  | var u =>
    refine ⟨fun v => ?_, fun w hne => ?_⟩
    · simp only [Expr.rename.var, Expr.mentions]
      by_cases huv : u = v
      · subst huv; simp
      · have hne' : r u ≠ r v := fun h => huv (hinj h)
        simp [huv, hne']
    · simp only [Expr.rename.var, Expr.mentions, beq_eq_false_iff_ne]
      exact hne u
  | sort _ | const _ _ => simp [Expr.rename.sort, Expr.rename.const, Expr.mentions]
  | app f a ihf iha =>
    obtain ⟨hf1, hf2⟩ := ihf r hinj
    obtain ⟨ha1, ha2⟩ := iha r hinj
    refine ⟨fun v => by simp [Expr.rename.app, Expr.mentions, hf1 v, ha1 v],
            fun w hne => by simp [Expr.rename.app, Expr.mentions, hf2 w hne, ha2 w hne]⟩
  | lam d b ihd ihb =>
    obtain ⟨hd1, hd2⟩ := ihd r hinj
    obtain ⟨hb1, hb2⟩ := ihb r.lift (ren_lift_injective hinj)
    refine ⟨fun v => by
              simp only [Expr.rename.lam, Expr.mentions, hd1 v]
              have h1 : (r v).castSucc = r.lift v.castSucc := (Ren.lift_castSucc r v).symm
              rw [h1, hb1 v.castSucc],
            fun w hne => by
              simp only [Expr.rename.lam, Expr.mentions, hd2 w hne, Bool.false_or]
              apply hb2 w.castSucc
              intro v hv
              cases v using Fin.lastCases with
              | last =>
                rw [Ren.lift_last] at hv
                have := congrArg Fin.val hv; simp at this; omega
              | cast u =>
                rw [Ren.lift_castSucc] at hv
                exact hne u (Fin.castSucc_injective _ hv)⟩
  | forallE d b ihd ihb =>
    obtain ⟨hd1, hd2⟩ := ihd r hinj
    obtain ⟨hb1, hb2⟩ := ihb r.lift (ren_lift_injective hinj)
    refine ⟨fun v => by
              simp only [Expr.rename.forallE, Expr.mentions, hd1 v]
              have h1 : (r v).castSucc = r.lift v.castSucc := (Ren.lift_castSucc r v).symm
              rw [h1, hb1 v.castSucc],
            fun w hne => by
              simp only [Expr.rename.forallE, Expr.mentions, hd2 w hne, Bool.false_or]
              apply hb2 w.castSucc
              intro v hv
              cases v using Fin.lastCases with
              | last =>
                rw [Ren.lift_last] at hv
                have := congrArg Fin.val hv; simp at this; omega
              | cast u =>
                rw [Ren.lift_castSucc] at hv
                exact hne u (Fin.castSucc_injective _ hv)⟩
  | letE t v b iht ihv ihb =>
    obtain ⟨ht1, ht2⟩ := iht r hinj
    obtain ⟨hv1, hv2⟩ := ihv r hinj
    obtain ⟨hb1, hb2⟩ := ihb r.lift (ren_lift_injective hinj)
    refine ⟨fun x => by
              simp only [Expr.rename.letE, Expr.mentions, ht1 x, hv1 x]
              have h1 : (r x).castSucc = r.lift x.castSucc := (Ren.lift_castSucc r x).symm
              rw [h1, hb1 x.castSucc],
            fun w hne => by
              simp only [Expr.rename.letE, Expr.mentions, ht2 w hne, hv2 w hne, Bool.false_or]
              apply hb2 w.castSucc
              intro y hy
              cases y using Fin.lastCases with
              | last =>
                rw [Ren.lift_last] at hy
                have := congrArg Fin.val hy; simp at this; omega
              | cast u =>
                rw [Ren.lift_castSucc] at hy
                exact hne u (Fin.castSucc_injective _ hy)⟩
  | ind _ _ _ ps idxs ihp ihi =>
    refine ⟨fun v => by
              simp [Expr.rename.ind, Expr.mentions, fun p => (ihp p r hinj).1 v,
                fun i => (ihi i r hinj).1 v],
            fun w hne => by
              simp [Expr.rename.ind, Expr.mentions, fun p => (ihp p r hinj).2 w hne,
                fun i => (ihi i r hinj).2 w hne]⟩
  | ctor _ _ _ _ ps fds rfds ihp ihf ihr =>
    refine ⟨fun v => by
              simp [Expr.rename.ctor, Expr.mentions, fun p => (ihp p r hinj).1 v,
                fun f => (ihf f r hinj).1 v, fun j => (ihr j r hinj).1 v],
            fun w hne => by
              simp [Expr.rename.ctor, Expr.mentions, fun p => (ihp p r hinj).2 w hne,
                fun f => (ihf f r hinj).2 w hne, fun j => (ihr j r hinj).2 w hne]⟩
  | recr _ _ _ _ ps ms cs idxs maj ihp ihm ihc ihi ihM =>
    refine ⟨fun v => by
              simp [Expr.rename.recr, Expr.mentions, (ihM r hinj).1 v,
                fun p => (ihp p r hinj).1 v, fun s => (ihm (.inl s) r hinj).1 v,
                fun a => (ihm (.inr a) r hinj).1 v,
                fun s c => (ihc (.inl s) c r hinj).1 v,
                fun a c => (ihc (.inr a) c r hinj).1 v,
                fun i => (ihi i r hinj).1 v],
            fun w hne => by
              simp [Expr.rename.recr, Expr.mentions, (ihM r hinj).2 w hne,
                fun p => (ihp p r hinj).2 w hne, fun s => (ihm (.inl s) r hinj).2 w hne,
                fun a => (ihm (.inr a) r hinj).2 w hne,
                fun s c => (ihc (.inl s) c r hinj).2 w hne,
                fun a c => (ihc (.inr a) c r hinj).2 w hne,
                fun i => (ihi i r hinj).2 w hne]⟩
  | quot _ _ α rel ihα ihr =>
    refine ⟨fun v => by simp [Expr.rename.quot, Expr.mentions, (ihα r hinj).1 v, (ihr r hinj).1 v],
            fun w hne => by simp [Expr.rename.quot, Expr.mentions, (ihα r hinj).2 w hne, (ihr r hinj).2 w hne]⟩
  | quotMk _ _ α rel a ihα ihr iha =>
    refine ⟨fun v => by simp [Expr.rename.quotMk, Expr.mentions, (ihα r hinj).1 v, (ihr r hinj).1 v, (iha r hinj).1 v],
            fun w hne => by simp [Expr.rename.quotMk, Expr.mentions, (ihα r hinj).2 w hne, (ihr r hinj).2 w hne, (iha r hinj).2 w hne]⟩
  | quotLift _ _ _ α rel β f h q ihα ihr ihβ ihf ihh ihq =>
    refine ⟨fun v => by
              simp [Expr.rename.quotLift, Expr.mentions, (ihα r hinj).1 v, (ihr r hinj).1 v, (ihβ r hinj).1 v,
                (ihf r hinj).1 v, (ihh r hinj).1 v, (ihq r hinj).1 v],
            fun w hne => by
              simp [Expr.rename.quotLift, Expr.mentions, (ihα r hinj).2 w hne, (ihr r hinj).2 w hne, (ihβ r hinj).2 w hne,
                (ihf r hinj).2 w hne, (ihh r hinj).2 w hne, (ihq r hinj).2 w hne]⟩
  | quotInd _ _ α rel β f q ihα ihr ihβ ihf ihq =>
    refine ⟨fun v => by
              simp [Expr.rename.quotInd, Expr.mentions, (ihα r hinj).1 v, (ihr r hinj).1 v, (ihβ r hinj).1 v,
                (ihf r hinj).1 v, (ihq r hinj).1 v],
            fun w hne => by
              simp [Expr.rename.quotInd, Expr.mentions, (ihα r hinj).2 w hne, (ihr r hinj).2 w hne, (ihβ r hinj).2 w hne,
                (ihf r hinj).2 w hne, (ihq r hinj).2 w hne]⟩

/-- Canonical `fieldTele.castEnd` entry at `a + q` is either `(ordinary q).type{ls}`
(for `q < nfields`) or `(recFieldBaseType r){ls}.wkN r` (for `q = nfields + r`). -/
private theorem fieldTele_castEnd_entry {ζ : Sigs} {E : Env ζ} {ℓ : Nat} {ι : IndSig}
    (η : Head ζ (.inductive ι)) (sSort : Fin ι.nsorts) (c : Fin (ι.nctors sSort))
    (ls : Fin ι.nlevels → Level ℓ)
    (q : Fin (ι.allCtorArity (.inl sSort) c)) :
    let Δ : Metalean.Ctx ζ ℓ ι.nparams (ι.nparams + ι.allCtorArity (.inl sSort) c) :=
      (((E.get η).block.ctors sSort c).fieldTele (E.get η).block η ls .var).castEnd (Nat.add_assoc ..)
    (Metalean.Ctx.entry (p := ι.nparams + q.val) Δ (by omega) (by omega)) =
      if hlt : q.val < (ι.ctors sSort c).nfields then
        (((E.get η).block.ctors sSort c).ordinary ⟨q.val, hlt⟩).type{ls}
      else
        let r : Fin (ι.ctors sSort c).nrecFields := ⟨q.val - (ι.ctors sSort c).nfields, by
          have := q.isLt; dsimp only [IndSig.allCtorArity, IndSig.allCtorNfields, IndSig.allCtorNrecFields] at this
          omega⟩
        have hEq : ι.nparams + (ι.ctors sSort c).nfields + r.val = ι.nparams + q.val := by
          dsimp only [r]; omega
        hEq ▸ ((Metalean.Checker.Value.recFieldBaseType E η sSort c r){ls}).wkN r.val := by
  intro Δ
  have hcastEntry : ∀ {x y : Nat} (heq : x = y) (T : Metalean.Ctx ζ ℓ ι.nparams x) (p : Nat)
      (h1 : ι.nparams ≤ p) (h2 : p < y),
      Metalean.Ctx.entry (p := p) (T.castEnd heq) h1 h2 = Metalean.Ctx.entry (p := p) T h1 (heq ▸ h2) := by
    rintro _ _ rfl _ _ _ _; rfl
  rw [hcastEntry]
  by_cases hlt : q.val < (ι.ctors sSort c).nfields
  · simp only [hlt, ↓reduceDIte]
    unfold Ctor.fieldTele
    rw [Metalean.Ctx.entry_append_left _ _ (by omega) (by omega)]
    have h1 := ((E.get η).block.ctors sSort c).ordinaryFieldTeleAux_entry η ls .var
      (ι.ctors sSort c).nfields le_rfl ⟨q.val, hlt⟩
    have hlift : ∀ k, Subst.liftN (Expr.var : Subst ζ ℓ ι.nparams ι.nparams) k = Subst.id := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        funext v
        cases v using Fin.lastCases with
        | last => simp [Subst.liftN, Subst.lift_last, Subst.id]
        | cast u => simp [Subst.liftN, Subst.lift_castSucc, ih, Subst.id, Expr.wk, Expr.wkFrom, Ren.wkFrom]
    simpa [Ctor.ordinaryFieldTele, hlift q.val, Expr.subst_id] using h1
  · simp only [hlt, ↓reduceDIte]
    set r : Fin (ι.ctors sSort c).nrecFields := ⟨q.val - (ι.ctors sSort c).nfields, by
      have := q.isLt; dsimp only [IndSig.allCtorArity, IndSig.allCtorNfields, IndSig.allCtorNrecFields] at this
      omega⟩
    have hqEq : ι.nparams + (ι.ctors sSort c).nfields + r.val = ι.nparams + q.val := by
      dsimp only [r]; omega
    unfold Ctor.fieldTele
    have h2 : Metalean.Ctx.entry (p := ι.nparams + q.val)
        ((((E.get η).block.ctors sSort c).ordinaryFieldTele η ls .var) ++
          ((E.get η).block.ctors sSort c).recursiveFieldTeleAux (E.get η).block η ls
            (fun i => (Expr.var i).wkN (ι.ctors sSort c).nfields)
            (Expr.boundVars ι.nparams (ι.ctors sSort c).nfields 0)
            (ι.ctors sSort c).nrecFields le_rfl)
        (by omega) (by omega) =
        Metalean.Ctx.entry (p := ι.nparams + q.val)
          (((E.get η).block.ctors sSort c).recursiveFieldTeleAux (E.get η).block η ls
            (fun i => (Expr.var i).wkN (ι.ctors sSort c).nfields)
            (Expr.boundVars ι.nparams (ι.ctors sSort c).nfields 0)
            (ι.ctors sSort c).nrecFields le_rfl)
          (by omega) (by omega) :=
      Metalean.Ctx.entry_append_right _ _ (by omega) (by omega) (by omega)
    rw [h2]
    have h3 := Metalean.Ctx.entry_ofTypes
      (fun f : Fin (ι.ctors sSort c).nrecFields =>
        (((E.get η).block.ctors sSort c).recursive f).instantiatedType (E.get η).block η ls
          (fun i => (Expr.var i).wkN (ι.ctors sSort c).nfields)
          (Fin.append (fun i => (Expr.var i).wkN (ι.ctors sSort c).nfields)
            (Expr.boundVars ι.nparams (ι.ctors sSort c).nfields 0))) r
    have hrb := Metalean.Checker.Value.recFieldBaseType_instL_subst E η sSort c r ls
      (fun i => (Expr.var i).wkN (ι.ctors sSort c).nfields)
      (Expr.boundVars ι.nparams (ι.ctors sSort c).nfields 0)
    have hsubId : Fin.append (fun i : Fin ι.nparams => ((Expr.var i : Expr ζ ℓ ι.nparams).wkN (ι.ctors sSort c).nfields))
        (Expr.boundVars ι.nparams (ι.ctors sSort c).nfields 0) = Subst.id := by
      funext v
      cases v using Fin.addCases with
      | left p => simp [Fin.append_left, Subst.id, Expr.wkN_eq_rename, Expr.rename.var, Ren.wkN]
      | right j => simp [Fin.append_right, Subst.id, Expr.boundVars]
    have hrb' : (Metalean.Checker.Value.recFieldBaseType E η sSort c r){ls} =
        (((E.get η).block.ctors sSort c).recursive r).instantiatedType (E.get η).block η ls
          (fun i => (Expr.var i).wkN (ι.ctors sSort c).nfields)
          (Fin.append (fun i => (Expr.var i).wkN (ι.ctors sSort c).nfields)
            (Expr.boundVars ι.nparams (ι.ctors sSort c).nfields 0)) := by
      have h1 := hrb
      conv at h1 => lhs; rw [hsubId, Expr.subst_id]
      exact h1
    rw [← hrb'] at h3
    unfold Ctor.recursiveFieldTeleAux
    have htransport : ∀ {p₁ p₂ : Nat} (heq : p₁ = p₂)
        (T : Metalean.Ctx ζ ℓ (ι.nparams + (ι.ctors sSort c).nfields)
          (ι.nparams + (ι.ctors sSort c).nfields + (ι.ctors sSort c).nrecFields))
        (h1 : ι.nparams + (ι.ctors sSort c).nfields ≤ p₁)
        (h2 : p₁ < ι.nparams + (ι.ctors sSort c).nfields + (ι.ctors sSort c).nrecFields)
        (rhs : Expr ζ ℓ p₁),
        Metalean.Ctx.entry (p := p₁) T h1 h2 = rhs →
        Metalean.Ctx.entry (p := p₂) T (heq ▸ h1) (heq ▸ h2) = heq ▸ rhs := by
      rintro _ _ rfl _ _ _ _ h; exact h
    exact htransport hqEq _ (by omega) (by omega) _ h3

/-- If canonical field `splitFields (perm.toMeta j)` mentions ordinary field `m`, then `j_m := (perm.toLean m).val < j.val`
AND `SrcFieldUsed dec sSort c j_m`: the support conversion of written field `j` places every mentioned positional field
in its support, and a support field is used. -/
private theorem perm_support_earlier_used {ζ : Sigs} {E : Env ζ} {ι : IndSig}
    {η : Head ζ (.inductive ι)} {sSort : Fin ι.nsorts} {c : Fin (ι.nctors sSort)}
    {dec : IndBlockDecor E η} {nodes : Nat → Option (Leap.SessionTheory.NodeView Std.U32)} {t : Std.U32}
    (hRU : ∀ (f : Nat) (_ : f < ι.allCtorArity (.inl sSort) c),
      Leap.SessionTheory.RawUses Layered.Session.index nodes t ι.nparams f ↔
        Leap.EndStatement.SrcFieldMentioned (dec.srcFields (.inl sSort) c) f)
    (j : Fin (ι.allCtorArity (.inl sSort) c))
    (hSC : Leap.SessionTheory.SupportConv Layered.Session.index E nodes t
      ((E.get η).block.params ++ dec.srcFields (.inl sSort) c)
      ((E.get η).block.params ++ Leap.SessionTheory.posFields E η (.inl sSort) c)
      (dec.ctorPerm (.inl sSort) c) (ι.allCtorNfields (.inl sSort) c) j) :
    let perm := dec.ctorPerm (.inl sSort) c
    match splitFields (perm.toMeta j) with
    | .inl f =>
      ∀ (m : Fin (ι.ctors sSort c).nfields) (_ : m.val < f.val),
        (((E.get η).block.ctors sSort c).ordinary f).type.mentions ⟨ι.nparams + m.val, by omega⟩ = true →
        let jm := perm.toLean ⟨m.val, by have := m.isLt; dsimp only [IndSig.allCtorArity, IndSig.allCtorNfields, IndSig.allCtorNrecFields]; omega⟩
        jm.val < j.val ∧ SrcFieldUsed dec sSort c jm.val ∧
          (∀ hm' : m.val < (perm.toMeta j).val, (((E.get η).block.params ++ Leap.SessionTheory.posFields E η (.inl sSort) c).entry (p := ι.nparams + (perm.toMeta j).val) (Nat.zero_le _) (by have := (perm.toMeta j).isLt; omega)).mentions ⟨ι.nparams + m.val, by omega⟩ = true)
    | .inr r =>
      ∀ (m : Fin (ι.ctors sSort c).nfields),
        (Metalean.Checker.Value.recFieldBaseType E η sSort c r).mentions ⟨ι.nparams + m.val, by omega⟩ = true →
        let jm := perm.toLean ⟨m.val, by have := m.isLt; dsimp only [IndSig.allCtorArity, IndSig.allCtorNfields, IndSig.allCtorNrecFields]; omega⟩
        jm.val < j.val ∧ SrcFieldUsed dec sSort c jm.val ∧
          (∀ hm' : m.val < (perm.toMeta j).val, (((E.get η).block.params ++ Leap.SessionTheory.posFields E η (.inl sSort) c).entry (p := ι.nparams + (perm.toMeta j).val) (Nat.zero_le _) (by have := (perm.toMeta j).isLt; omega)).mentions ⟨ι.nparams + m.val, by omega⟩ = true) := by
  intro perm
  have hArity : ι.allCtorArity (.inl sSort) c = (ι.ctors sSort c).nfields + (ι.ctors sSort c).nrecFields := rfl
  have hHelper : ∀ (m : Fin (ι.ctors sSort c).nfields) (hm : m.val < (perm.toMeta j).val),
      (Metalean.Ctx.entry (p := ι.nparams + (perm.toMeta j).val)
        ((((E.get η).block.ctors sSort c).fieldTele (E.get η).block η Level.param .var).castEnd (Nat.add_assoc ..))
        (by omega) (Nat.add_lt_add_left (perm.toMeta j).isLt ι.nparams)).mentions ⟨ι.nparams + m.val, by omega⟩ = true →
      let jm := perm.toLean ⟨m.val, by have := m.isLt; omega⟩
      jm.val < j.val ∧ SrcFieldUsed dec sSort c jm.val ∧ (∀ hm' : m.val < (perm.toMeta j).val, (((E.get η).block.params ++ Leap.SessionTheory.posFields E η (.inl sSort) c).entry (p := ι.nparams + (perm.toMeta j).val) (Nat.zero_le _) (by have := (perm.toMeta j).isLt; omega)).mentions ⟨ι.nparams + m.val, by omega⟩ = true) := by
    intro m hm hment jm
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hτm, _⟩ := hSC
    have hpos : ((E.get η).block.params ++ Leap.SessionTheory.posFields E η (.inl sSort) c).entry
        (p := ι.nparams + (perm.toMeta j).val) (Nat.zero_le _) (by have := (perm.toMeta j).isLt; omega) =
        Metalean.Ctx.entry (p := ι.nparams + (perm.toMeta j).val)
          ((((E.get η).block.ctors sSort c).fieldTele (E.get η).block η Level.param .var).castEnd (Nat.add_assoc ..))
          (by omega) (Nat.add_lt_add_left (perm.toMeta j).isLt ι.nparams) := by
      rw [Ctx.entry_append_right _ _ (by omega) (by omega) (by omega)]
      rfl
    have hmentP : (((E.get η).block.params ++ Leap.SessionTheory.posFields E η (.inl sSort) c).entry
        (p := ι.nparams + (perm.toMeta j).val) (Nat.zero_le _) (by have := (perm.toMeta j).isLt; omega)).mentions
        ⟨ι.nparams + m.val, by omega⟩ = true := by rw [hpos]; exact hment
    obtain ⟨hlt, -, huse, -⟩ := hτm m.val hm m.isLt hmentP
    exact ⟨hlt, (hRU _ (by have := jm.isLt; omega)).mp huse, fun _ => hmentP⟩
  have hfe := fieldTele_castEnd_entry (E := E) η sSort c Level.param (perm.toMeta j)
  dsimp only [splitFields]
  by_cases hlt : (perm.toMeta j).val < (ι.ctors sSort c).nfields
  · simp only [hlt, ↓reduceDIte]
    intro m hm hment
    have hfe' : Metalean.Ctx.entry (p := ι.nparams + (perm.toMeta j).val)
        ((((E.get η).block.ctors sSort c).fieldTele (E.get η).block η Level.param .var).castEnd (Nat.add_assoc ..))
        (by omega) (by omega) =
        (((E.get η).block.ctors sSort c).ordinary ⟨(perm.toMeta j).val, hlt⟩).type := by
      simpa [hlt, Expr.instL_param] using hfe
    exact hHelper m hm (by rw [hfe']; exact hment)
  · simp only [hlt, ↓reduceDIte]
    intro m hment
    have hmLt : m.val < (perm.toMeta j).val := by have := m.isLt; omega
    set r : Fin (ι.ctors sSort c).nrecFields := ⟨(perm.toMeta j).val - (ι.ctors sSort c).nfields, by
      have := (perm.toMeta j).isLt; omega⟩
    have hfe' : Metalean.Ctx.entry (p := ι.nparams + (perm.toMeta j).val)
        ((((E.get η).block.ctors sSort c).fieldTele (E.get η).block η Level.param .var).castEnd (Nat.add_assoc ..))
        (Nat.le_add_right _ _) (Nat.add_lt_add_left (perm.toMeta j).isLt ι.nparams) =
        (show ι.nparams + (ι.ctors sSort c).nfields + r.val = ι.nparams + (perm.toMeta j).val by dsimp [r]; omega) ▸
          (Metalean.Checker.Value.recFieldBaseType E η sSort c r).wkN r.val := by
      simpa [hlt, Expr.instL_param] using hfe
    apply hHelper m hmLt
    rw [hfe']
    have hEq : ι.nparams + (ι.ctors sSort c).nfields + r.val = ι.nparams + (perm.toMeta j).val := by dsimp [r]; omega
    have hcastM : ∀ {a b : Nat} (heq : a = b) (e : Expr ζ ι.nlevels a) (v : Nat) (hva : v < a) (hvb : v < b),
        (heq ▸ e).mentions ⟨v, hvb⟩ = e.mentions ⟨v, hva⟩ := by rintro _ _ rfl _ _ _ _; rfl
    rw [hcastM hEq _ (ι.nparams + m.val) (by omega) (by omega)]
    rw [Expr.wkN_eq_rename]
    have hwkInj : Function.Injective (Ren.wkN (n := ι.nparams + (ι.ctors sSort c).nfields) r.val) :=
      fun x y h => Fin.ext (by have := congrArg Fin.val h; simpa [Ren.wkN] using this)
    have hvEq : (⟨ι.nparams + m.val, by omega⟩ : Var (ι.nparams + (ι.ctors sSort c).nfields + r.val)) =
        Ren.wkN r.val ⟨ι.nparams + m.val, by omega⟩ := Fin.ext (by simp [Ren.wkN])
    rw [hvEq, (mentions_rename_inj _ _ hwkInj).1]
    exact hment

/-- Purely Metalean subterm substitution congruence: if `E[Γ] ⊢ e.subst σ₁ : T` and `σ₁ v ≡ σ₂ v`
at some type for every variable `v` syntactically mentioned by `e`, then
`E[Γ] ⊢ e.subst σ₁ ≡ e.subst σ₂ : T` (with zero typing requirement on unmentioned slots!). -/
private theorem subst_congr_of_mentions {ζ : Sigs} {E : Env ζ} {ℓ k n : Nat}
    {Γ : Metalean.Ctx ζ ℓ 0 n} {e : Expr ζ ℓ k} {σ₁ σ₂ : Subst ζ ℓ k n} {T : Expr ζ ℓ n}
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (he : E[Γ] ⊢ e.subst σ₁ : T)
    (hσ : ∀ (v : Var k), e.mentions v = true → ∃ Tv, E[Γ] ⊢ σ₁ v ≡ σ₂ v : Tv) :
    E[Γ] ⊢ e.subst σ₁ ≡ e.subst σ₂ : T := by
  induction e generalizing n Γ T with
  | var v =>
    obtain ⟨Tv, hEq⟩ := hσ v (by simp [Expr.mentions])
    exact Defeq.retype hE hΓ hEq he
  | sort _ | const _ _ =>
    simpa [Expr.subst_sort, Expr.subst_const] using he
  | app f a ihf iha =>
    simp only [Expr.subst_app] at he ⊢
    obtain ⟨D, B, hf, ha, _⟩ := Defeq.app_inv he
    have hf' := ihf hΓ hf (fun v hv => hσ v (by simp [Expr.mentions, hv]))
    have ha' := iha hΓ ha (fun v hv => hσ v (by simp [Expr.mentions, hv]))
    have ⟨⟨uD, hDom⟩, ⟨uB, hCod⟩⟩ := Defeq.forallE_inv hf.regular.choose_spec
    have hBinst : E[Γ] ⊢ B.inst (a.subst σ₁) ≡ B.inst (a.subst σ₂) : .sort uB := by
      have hsubEq : E[Γ] ⊢ Subst.id.extend (a.subst σ₁) ≡ Subst.id.extend (a.subst σ₂) ⊣ Γ.snoc D :=
        SubstEq.extend (by simpa [Expr.subst_id] using ha') (SubstWF.id hΓ)
      exact (CtxWF.teleWF (hΓ.snoc ⟨uD, hDom⟩)).substitution_congr hsubEq hCod
    exact Defeq.retype hE hΓ (Defeq.appDF hDom hCod hf' ha' hBinst) he
  | lam d b ihd ihb =>
    simp only [Expr.subst_lam] at he ⊢
    obtain ⟨B, hb, hTpi⟩ := Defeq.lam_inv he hΓ
    have ⟨uT, hPiSort⟩ := hTpi.right
    have ⟨⟨uD, hDom⟩, ⟨uB, hCod⟩⟩ := Defeq.forallE_inv hPiSort
    have hd' := ihd hΓ hDom (fun v hv => hσ v (by simp [Expr.mentions, hv]))
    have hΓ' : E[Γ.snoc (d.subst σ₁)] ⊢ ok := hΓ.snoc ⟨uD, hDom⟩
    have hσ' : ∀ w, b.mentions w = true → ∃ Tw, E[Γ.snoc (d.subst σ₁)] ⊢ σ₁.lift w ≡ σ₂.lift w : Tw := by
      intro w hw
      cases w using Fin.lastCases with
      | last => exact ⟨_, by simpa [Subst.lift_last] using hΓ'.var (Fin.last n)⟩
      | cast u =>
        obtain ⟨Tu, hEq⟩ := hσ u (by simp [Expr.mentions, hw])
        exact ⟨Tu.wk, by simpa [Subst.lift_castSucc] using hEq.wk (d.subst σ₁)⟩
    have hb' := ihb hΓ' hb hσ'
    have hCod' : E[Γ.snoc (d.subst σ₁)] ⊢ B : .sort uB := hCod
    exact Defeq.retype hE hΓ (Defeq.lamDF hd' hCod' (Defeq.snocConv hd' hCod') hb' (Defeq.snocConv hd' hb')) he
  | forallE d b ihd ihb =>
    simp only [Expr.subst_forallE] at he ⊢
    obtain ⟨u₁, u₂, hd, hb, _⟩ := Defeq.forallE_ty_inv he
    have hd' := ihd hΓ hd (fun v hv => hσ v (by simp [Expr.mentions, hv]))
    have hΓ' : E[Γ.snoc (d.subst σ₁)] ⊢ ok := hΓ.snoc ⟨u₁, hd⟩
    have hσ' : ∀ w, b.mentions w = true → ∃ Tw, E[Γ.snoc (d.subst σ₁)] ⊢ σ₁.lift w ≡ σ₂.lift w : Tw := by
      intro w hw
      cases w using Fin.lastCases with
      | last => exact ⟨_, by simpa [Subst.lift_last] using hΓ'.var (Fin.last n)⟩
      | cast u =>
        obtain ⟨Tu, hEq⟩ := hσ u (by simp [Expr.mentions, hw])
        exact ⟨Tu.wk, by simpa [Subst.lift_castSucc] using hEq.wk (d.subst σ₁)⟩
    have hb' := ihb hΓ' hb hσ'
    exact Defeq.retype hE hΓ (Defeq.forallEDF hd' hb' (Defeq.snocConv hd' hb')) he
  | letE t v b iht ihv ihb =>
    simp only [Expr.subst_letE] at he ⊢
    obtain ⟨r, ⟨ut, ht⟩, hv, hbInst, _⟩ := Defeq.letE_inv he hΓ
    have ht' := iht hΓ ht (fun w hw => hσ w (by simp [Expr.mentions, hw]))
    have hv' := ihv hΓ hv (fun w hw => hσ w (by simp [Expr.mentions, hw]))
    have hsub1 : (b.subst σ₁.lift).inst (v.subst σ₁) = b.subst (σ₁.extend (v.subst σ₁)) := by
      rw [Expr.inst, Expr.subst_subst, subst_comp_lift_extend]
    have hsub2 : (b.subst σ₂.lift).inst (v.subst σ₂) = b.subst (σ₂.extend (v.subst σ₂)) := by
      rw [Expr.inst, Expr.subst_subst, subst_comp_lift_extend]
    rw [hsub1] at hbInst
    have hσ' : ∀ w, b.mentions w = true → ∃ Tw, E[Γ] ⊢ (σ₁.extend (v.subst σ₁)) w ≡ (σ₂.extend (v.subst σ₂)) w : Tw := by
      intro w hw
      cases w using Fin.lastCases with
      | last => exact ⟨t.subst σ₁, by simpa [Subst.extend_last] using hv'⟩
      | cast u =>
        obtain ⟨Tu, hEq⟩ := hσ u (by simp [Expr.mentions, hw])
        exact ⟨Tu, by simpa [Subst.extend_castSucc] using hEq⟩
    have hb' := ihb hΓ hbInst hσ'
    rw [← hsub1, ← hsub2] at hb'
    have hzeta1 := Defeq.zeta ht hv hb'.left.regular.choose_spec hb'.left
    have hzeta2 := Defeq.zeta ht'.right (Defeq.defeqDF ht' hv'.right) hb'.right.regular.choose_spec hb'.right
    exact Defeq.retype hE hΓ ((hzeta1.trans hb').trans hzeta2.symm) he
  | ind η s ls ps is ihp ihi =>
    simp only [Expr.subst_ind] at he ⊢
    obtain ⟨ps₀, is₀, hps₀, his₀, _⟩ := Defeq.ind_inv he
    have hps' : ∀ p, E[Γ] ⊢ ps₀ p ≡ (ps p).subst σ₂ : (E.get η).block.paramType ls ps₀ p := fun p =>
      (hps₀ p).trans (ihp p hΓ (hps₀ p).right (fun v hv => hσ v (by
        simp only [Expr.mentions, Bool.or_eq_true, List.any_eq_true]
        exact Or.inl ⟨p, List.mem_finRange p, hv⟩)))
    have his' : ∀ i, E[Γ] ⊢ is₀ i ≡ (is i).subst σ₂ : (E.get η).block.indexType ls s ps₀ is₀ i := fun i =>
      (his₀ i).trans (ihi i hΓ (his₀ i).right (fun v hv => hσ v (by
        simp only [Expr.mentions, Bool.or_eq_true, List.any_eq_true]
        exact Or.inr ⟨i, List.mem_finRange i, hv⟩)))
    have h1 := Defeq.indDF hps₀ his₀
    have h2 := Defeq.indDF hps' his'
    exact Defeq.retype hE hΓ (h1.symm.trans h2) he
  | ctor η s c ls ps fds rfds ihp ihf ihr =>
    simp only [Expr.subst_ctor] at he ⊢
    have hB := hE.inductiveWF η
    obtain ⟨ps₀, fds₀, rfds₀, hps₀, hfds₀, hrfds₀, htarget₀, _⟩ := Defeq.ctor_inv he
    have hps' : ∀ p, E[Γ] ⊢ ps₀ p ≡ (ps p).subst σ₂ : (E.get η).block.paramType ls ps₀ p := fun p =>
      (hps₀ p).trans (ihp p hΓ (hps₀ p).right (fun v hv => hσ v (by
        simp only [Expr.mentions, Bool.or_eq_true, List.any_eq_true]
        exact Or.inl (Or.inl ⟨p, List.mem_finRange p, hv⟩))))
    have hfds' : ∀ f, E[Γ] ⊢ fds₀ f ≡ (fds f).subst σ₂ :
        (((E.get η).block.ctors s c).ordinary f).type{ls}.subst
          (Fin.append ps₀ fun prev : Fin f.val => fds₀ (prev.castLE f.isLt.le)) := fun f =>
      (hfds₀ f).trans (ihf f hΓ (hfds₀ f).right (fun v hv => hσ v (by
        simp only [Expr.mentions, Bool.or_eq_true, List.any_eq_true]
        exact Or.inl (Or.inr ⟨f, List.mem_finRange f, hv⟩))))
    have hrfds' : ∀ r, E[Γ] ⊢ rfds₀ r ≡ (rfds r).subst σ₂ :
        (((E.get η).block.ctors s c).recursive r).instantiatedType (E.get η).block η ls ps₀ (Fin.append ps₀ fds₀) := fun r =>
      (hrfds₀ r).trans (ihr r hΓ (hrfds₀ r).right (fun v hv => hσ v (by
        simp only [Expr.mentions, Bool.or_eq_true, List.any_eq_true]
        exact Or.inr ⟨r, List.mem_finRange r, hv⟩)))
    have hord₁ := fun f => hB.ordinaryFieldExpr_congr s c f hps₀ (fun g _ => hfds₀ g)
    have hrec₁ := fun r => (hB.recursiveFieldExpr_congr s c r hps₀ hfds₀).choose_spec
    have h1 := Defeq.ctorDF hps₀ hfds₀ hrfds₀ hord₁ hrec₁ htarget₀
    have hord₂ := fun f => hB.ordinaryFieldExpr_congr s c f hps' (fun g _ => hfds' g)
    have hrec₂ := fun r => (hB.recursiveFieldExpr_congr s c r hps' hfds').choose_spec
    have htarget₂ := Defeq.indDF hps' (fun i => hB.targetIndex_congr s c i hps' hfds')
    have h2 := Defeq.ctorDF hps' hfds' hrfds' hord₂ hrec₂ htarget₂
    exact Defeq.retype hE hΓ (h1.symm.trans h2) he
  | recr η sAll ls l ps ms mins is maj ihp ihm ihc ihi ihM =>
    simp only [Expr.subst_recr] at he ⊢
    have hB := hE.inductiveWF η
    obtain ⟨ps₀, ms₀, mins₀, is₀, maj₀, hall, hps₀, hms₀, hmins₀, his₀, hmaj₀, hres₀, _⟩ := Defeq.recr_inv he
    have hps' : ∀ p, E[Γ] ⊢ ps₀ p ≡ (ps p).subst σ₂ : (E.get η).block.paramType ls ps₀ p := fun p =>
      (hps₀ p).trans (ihp p hΓ (hps₀ p).right (fun v hv => hσ v (by
        simp only [Expr.mentions, Bool.or_eq_true, List.any_eq_true]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨p, List.mem_finRange p, hv⟩))))))))
    have hms' : ∀ t, E[Γ] ⊢ ms₀ t ≡ (ms t).subst σ₂ : E.allMotiveType η ls ps₀ l t := fun t =>
      (hms₀ t).trans (ihm t hΓ (hms₀ t).right (fun v hv => hσ v (by
        simp only [Expr.mentions, Bool.or_eq_true, List.any_eq_true]
        cases t with
        | inl s => exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨s, List.mem_finRange s, hv⟩)))))
        | inr a => exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨a, List.mem_finRange a, hv⟩)))))))
    have hmins' : ∀ t c, E[Γ] ⊢ mins₀ t c ≡ (mins t c).subst σ₂ : E.allCaseFnType η ls ps₀ ms₀ t c := fun t c =>
      (hmins₀ t c).trans (ihc t c hΓ (hmins₀ t c).right (fun v hv => hσ v (by
        simp only [Expr.mentions, Bool.or_eq_true, List.any_eq_true]
        cases t with
        | inl s => exact Or.inl (Or.inl (Or.inl (Or.inr ⟨s, List.mem_finRange s, c, List.mem_finRange c, hv⟩)))
        | inr a => exact Or.inl (Or.inl (Or.inr ⟨a, List.mem_finRange a, c, List.mem_finRange c, hv⟩)))))
    have his' : ∀ i, E[Γ] ⊢ is₀ i ≡ (is i).subst σ₂ : E.allIndexType η ls sAll ps₀ is₀ i := fun i =>
      (his₀ i).trans (ihi i hΓ (his₀ i).right (fun v hv => hσ v (by
        simp only [Expr.mentions, Bool.or_eq_true, List.any_eq_true]
        exact Or.inl (Or.inr ⟨i, List.mem_finRange i, hv⟩))))
    have hmaj' : E[Γ] ⊢ maj₀ ≡ maj.subst σ₂ : (E.get η).block.sortType η sAll ls ps₀ is₀ :=
      hmaj₀.trans (ihM hΓ hmaj₀.right (fun v hv => hσ v (by
        simp only [Expr.mentions, Bool.or_eq_true]
        exact Or.inr hv)))
    have h1 := Defeq.recrDF hall hps₀ hms₀ hmins₀ his₀ hmaj₀ hres₀
    have hres₂ := hB.motiveResult_congr sAll hΓ hps' (hms' sAll) his' hmaj'
    have h2 := Defeq.recrDF hall hps' hms' hmins' his' hmaj' hres₂
    exact Defeq.retype hE hΓ (h1.symm.trans h2) he
  | quot η l α r ihα ihr =>
    simp only [Expr.subst_quot] at he ⊢
    obtain ⟨hα, hr⟩ := Defeq.quot_formation_inv he
    have hα' := ihα hΓ hα (fun v hv => hσ v (by simp [Expr.mentions, hv]))
    have hr' := ihr hΓ hr (fun v hv => hσ v (by simp [Expr.mentions, hv]))
    exact Defeq.retype hE hΓ (Defeq.quotDF hα' hr') he
  | quotMk η l α r a ihα ihr iha =>
    simp only [Expr.subst_quotMk] at he ⊢
    obtain ⟨α₀, r₀, a₀, hα₀, hr₀, ha₀, _⟩ := Defeq.quotMk_prem he
    have hα' := hα₀.trans (ihα hΓ hα₀.right (fun v hv => hσ v (by simp [Expr.mentions, hv])))
    have hr' := hr₀.trans (ihr hΓ hr₀.right (fun v hv => hσ v (by simp [Expr.mentions, hv])))
    have ha' := ha₀.trans (iha hΓ ha₀.right (fun v hv => hσ v (by simp [Expr.mentions, hv])))
    have h1 := Defeq.quotMkDF (η := η) hα₀ hr₀ ha₀
    have h2 := Defeq.quotMkDF (η := η) hα' hr' ha'
    exact Defeq.retype hE hΓ (h1.symm.trans h2) he
  | quotLift η u v α r β f h q ihα ihr ihβ ihf ihh ihq =>
    simp only [Expr.subst_quotLift] at he ⊢
    obtain ⟨α₀, r₀, β₀, f₀, h₀, q₀, hα₀, hr₀, hβ₀, hf₀, hh₀, hq₀, _⟩ := Defeq.quotLift_prem he
    have hα' := hα₀.trans (ihα hΓ hα₀.right (fun w hw => hσ w (by simp [Expr.mentions, hw])))
    have hr' := hr₀.trans (ihr hΓ hr₀.right (fun w hw => hσ w (by simp [Expr.mentions, hw])))
    have hβ' := hβ₀.trans (ihβ hΓ hβ₀.right (fun w hw => hσ w (by simp [Expr.mentions, hw])))
    have hf' := hf₀.trans (ihf hΓ hf₀.right (fun w hw => hσ w (by simp [Expr.mentions, hw])))
    have hh' := hh₀.trans (ihh hΓ hh₀.right (fun w hw => hσ w (by simp [Expr.mentions, hw])))
    have hq' := hq₀.trans (ihq hΓ hq₀.right (fun w hw => hσ w (by simp [Expr.mentions, hw])))
    have h1 := Defeq.quotLiftDF hα₀ hr₀ hβ₀ hf₀ hh₀ hq₀
    have h2 := Defeq.quotLiftDF hα' hr' hβ' hf' hh' hq'
    exact Defeq.retype hE hΓ (h1.symm.trans h2) he
  | quotInd η u α r β f q ihα ihr ihβ ihf ihq =>
    simp only [Expr.subst_quotInd] at he ⊢
    obtain ⟨α₀, r₀, β₀, f₀, q₀, hα₀, hr₀, hβ₀, hf₀, hq₀, hres₀, _⟩ := Defeq.quotInd_prem he
    have hα' := hα₀.trans (ihα hΓ hα₀.right (fun w hw => hσ w (by simp [Expr.mentions, hw])))
    have hr' := hr₀.trans (ihr hΓ hr₀.right (fun w hw => hσ w (by simp [Expr.mentions, hw])))
    have hβ' := hβ₀.trans (ihβ hΓ hβ₀.right (fun w hw => hσ w (by simp [Expr.mentions, hw])))
    have hf' := hf₀.trans (ihf hΓ hf₀.right (fun w hw => hσ w (by simp [Expr.mentions, hw])))
    have hq' := hq₀.trans (ihq hΓ hq₀.right (fun w hw => hσ w (by simp [Expr.mentions, hw])))
    have ⟨⟨_, hDom⟩, ⟨uCod, hCod⟩⟩ := Defeq.forallE_inv hβ₀.regular.choose_spec
    have hCodInst : E[Γ] ⊢ Expr.prop.inst q₀ ≡ Expr.prop.inst (q.subst σ₂) : .sort uCod := by
      simpa [Expr.prop, Expr.inst] using hCod.substitution (SubstWF.inst hΓ hq₀.left)
    have hres₂ := Defeq.appDF hDom hCod hβ' hq' hCodInst
    have h1 := Defeq.quotIndDF hα₀ hr₀ hβ₀ hf₀ hq₀ hres₀
    have h2 := Defeq.quotIndDF hα' hr' hβ' hf' hq' hres₂
    exact Defeq.retype hE hΓ (h1.symm.trans h2) he

private theorem cast_expr_instL_pt {ζ : Sigs} {ℓ₁ ℓ₂ ℓ' k : Nat}
    (h : ℓ₁ = ℓ₂) (x : Expr ζ ℓ₁ k) (ls₁ : Param ℓ₁ → Level ℓ') (ls₂ : Param ℓ₂ → Level ℓ')
    (heq : ∀ j : Param ℓ₁, ls₁ j = ls₂ ⟨j.val, h ▸ j.isLt⟩) :
    (h ▸ x : Expr ζ ℓ₂ k){ls₂} = x{ls₁} := by
  subst h
  congr 1; funext j; exact (heq j).symm

private theorem cast_ctx_instL_pt {ζ : Sigs} {ℓ₁ ℓ₂ ℓ' a b : Nat}
    (h : ℓ₁ = ℓ₂) (Δ : Metalean.Ctx ζ ℓ₁ a b) (ls₁ : Param ℓ₁ → Level ℓ') (ls₂ : Param ℓ₂ → Level ℓ')
    (heq : ∀ j : Param ℓ₁, ls₁ j = ls₂ ⟨j.val, h ▸ j.isLt⟩) :
    (h ▸ Δ : Metalean.Ctx ζ ℓ₂ a b){ls₂} = Δ{ls₁} := by
  subst h
  congr 1; funext j; exact (heq j).symm

private theorem cast_ctx_pi_pt {ζ : Sigs} {ℓ₁ ℓ₂ a b : Nat} (h : ℓ₁ = ℓ₂)
    (Δ : Metalean.Ctx ζ ℓ₁ a b) (r : Expr ζ ℓ₁ b) :
    (h ▸ Δ.pi r : Expr ζ ℓ₂ a) = (h ▸ Δ : Metalean.Ctx ζ ℓ₂ a b).pi (h ▸ r) := by
  subst h; rfl

private theorem tailPi_eq_end_pt {ζ : Sigs} {ℓ a b k : Nat}
    (Δ : Metalean.Ctx ζ ℓ a b) (ret : Expr ζ ℓ b) (ha : a ≤ k) (hb : k ≤ b) (hk : k = b) :
    tailPi Δ ret k ha hb = hk ▸ ret := by
  subst hk; exact tailPi_end Δ ret

private theorem ctx_pi_nil_eq_pt {ζ : Sigs} {ℓ a x : Nat} (hx : x = a)
    (Φ : Metalean.Ctx ζ ℓ a x) (r : Expr ζ ℓ x) :
    Φ.pi r = hx ▸ r := by
  subst hx
  cases Φ with
  | nil => rfl
  | snoc Δ' _ => exfalso; have := Δ'.le; omega

private theorem generic_ctx_wf_pt {ζ : Sigs} {E : Env ζ} {ℓ : Nat} {ι : IndSig}
    {η : Head ζ (.inductive ι)} (hE : EnvWF E) (ls : Fin ι.nlevels → Level ℓ) :
    E[(E.get η).block.params{ls}] ⊢ ok := by
  have hparams := (hE.inductiveWF η).params.instLevel (Q := fun _ => True) ls fun _ => trivial
  simpa using hparams.appendCtxWF (Γ := .nil) .nil

private theorem generic_ps_typed_pt {ζ : Sigs} {E : Env ζ} {ℓ : Nat} {ι : IndSig}
    {η : Head ζ (.inductive ι)} (hE : EnvWF E) (ls : Fin ι.nlevels → Level ℓ) :
    ∀ p : Fin ι.nparams,
      E[(E.get η).block.params{ls}] ⊢ (Subst.id : Subst ζ ℓ ι.nparams ι.nparams) p :
        (E.get η).block.paramType ls Subst.id p := by
  intro p
  have hΓ₀ := generic_ctx_wf_pt (η := η) hE ls
  have hvar := hΓ₀.var p
  rw [← Metalean.Ctx.get_instL] at hvar
  rw [← Inductive.paramType_eq_get_subst, Expr.subst_id]
  exact hvar

private theorem typeEq_defeq_at_pt {ζ : Sigs} {E : Env ζ} {ℓ n : Nat}
    {Γ : Metalean.Ctx ζ ℓ 0 n} {A B : Expr ζ ℓ n} {u : Level ℓ}
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (h : E[Γ] ⊢ A ≡ B typ) (hA : E[Γ] ⊢ A : .sort u) :
    E[Γ] ⊢ A ≡ B : .sort u := by
  induction h using Relation.TransGen.trans_induction_on with
  | single h1 =>
    obtain ⟨u', h1⟩ := h1
    have hu : u' = u := TypeEq.sort_inj hE hΓ (Defeq.uniqTy hE hΓ h1.left hA)
    exact hu ▸ h1
  | trans _ _ ih1 ih2 =>
    have h1 := ih1 hA
    exact h1.trans (ih2 h1.right)

/-- Branch 2 (`Prop`-level structure) of `sound_projType`. -/
private theorem wkClosed_mentions_false_pt {ζ : Sigs} {ℓ : Nat} (e : Expr ζ ℓ 0) :
    ∀ {n : Nat} (v : Var n), (e.wkClosed (n := n)).mentions v = false
  | 0, v => v.elim0
  | n + 1, v => by
    have hinj : Function.Injective (Ren.wkFrom (n := n) n) := fun a b h => by
      have := congrArg Fin.val h
      simp [Ren.wkFrom, a.isLt, b.isLt] at this
      exact Fin.ext this
    change ((e.wkClosed (n := n)).rename (Ren.wkFrom n)).mentions v = false
    by_cases hv : v.val < n
    · have hw : Ren.wkFrom n ⟨v.val, hv⟩ = v := by
        apply Fin.ext; simp [Ren.wkFrom, hv]
      rw [← hw, (mentions_rename_inj _ _ hinj).1]
      exact wkClosed_mentions_false_pt e _
    · exact (mentions_rename_inj _ _ hinj).2 v (fun u h => by
        have := congrArg Fin.val h
        simp [Ren.wkFrom, u.isLt] at this
        omega)

private theorem apps_mentions_false_pt {ζ : Sigs} {ℓ n : Nat} (v : Var n) :
    ∀ {k : Nat} (e : Expr ζ ℓ n) (args : Fin k → Expr ζ ℓ n),
      e.mentions v = false → (∀ i, (args i).mentions v = false) → (e.apps args).mentions v = false
  | 0, e, args, he, _ => by simpa using he
  | k + 1, e, args, he, ha => by
    rw [Expr.apps_last]
    simp only [Expr.mentions, apps_mentions_false_pt v e _ he (fun i => ha _), ha, Bool.or_self]

private theorem apps_wk_pt {ζ : Sigs} {ℓ n : Nat} :
    ∀ {k : Nat} (e : Expr ζ ℓ n) (args : Fin k → Expr ζ ℓ n),
      (e.apps args).wk = e.wk.apps (fun i => (args i).wk)
  | 0, e, args => by simp
  | k + 1, e, args => by
    rw [Expr.apps_last, Expr.apps_last]
    change Expr.app ((e.apps fun i => args i.castSucc).wk) (args (Fin.last k)).wk = _
    rw [apps_wk_pt]

private theorem tailPi_body_avoids {L : LogicalWorld} {cd : DeclInfo} {hndC : cd.params.Nodup}
    {k p : Nat} {Θc : Metalean.Ctx L.ζ cd.params.length 0 k} {retc : Expr L.ζ cd.params.length k}
    (hdenC' : ExprDenotes L.E .all L.B L.nodes L.srcLevels cd.params hndC .nil (fun _ => none)
      cd.ty (Θc.pi retc)) (hp : p < k)
    (hTailMc : (tailPi Θc retc (p + 1) (Nat.zero_le _) (by omega)).mentions (Fin.last p) = false)
    (b : Std.U32) (hpb : PiBodyAt L.nodes cd.ty p b) : NodesAvoids L.nodes b 0 := by
  have hpeel : ∀ (q : Nat) (hq : q ≤ p) (e₀ : Std.U32)
      (Ξ₀ : Leap.EndStatement.LocalContext L.ζ cd.params.length q q),
      (q = 0 → e₀ = cd.ty) →
      (∀ q', q = q' + 1 → PiBodyAt L.nodes cd.ty q' e₀) →
      ExprDenotes L.E .all L.B L.nodes L.srcLevels cd.params hndC Ξ₀ (fun _ => none)
        e₀ (tailPi Θc retc q (Nat.zero_le q) (by omega)) →
      ∃ Ξ₁ : Leap.EndStatement.LocalContext L.ζ cd.params.length (p + 1) (p + 1),
        ExprDenotes L.E .all L.B L.nodes L.srcLevels cd.params hndC Ξ₁ (fun _ => none)
          b (tailPi Θc retc (p + 1) (Nat.zero_le _) (by omega)) := by
    intro q hq
    have hrec : ∀ (rem : Nat) (q : Nat) (_ : p - q = rem) (hq : q ≤ p)
        (e₀ : Std.U32) (Ξ₀ : Leap.EndStatement.LocalContext L.ζ cd.params.length q q),
        (q = 0 → e₀ = cd.ty) →
        (∀ q', q = q' + 1 → PiBodyAt L.nodes cd.ty q' e₀) →
        ExprDenotes L.E .all L.B L.nodes L.srcLevels cd.params hndC Ξ₀ (fun _ => none)
          e₀ (tailPi Θc retc q (Nat.zero_le q) (by omega)) →
        ∃ Ξ₁ : Leap.EndStatement.LocalContext L.ζ cd.params.length (p + 1) (p + 1),
          ExprDenotes L.E .all L.B L.nodes L.srcLevels cd.params hndC Ξ₁ (fun _ => none)
            b (tailPi Θc retc (p + 1) (Nat.zero_le _) (by omega)) := by
      intro rem
      induction rem with
      | zero =>
        intro q hrem hq e₀ Ξ₀ hq0 hqb hd₀
        have hqp : q = p := by omega
        subst q
        rw [tailPi_step Θc retc (Nat.zero_le _) (by omega)] at hd₀
        obtain ⟨_, b', hnd₀, _, hb₀⟩ := exprDenotes_pi_node hd₀
        have hφ0 : Leap.EndStatement.liftFree (fun _ => (none : Option (Var (p)))) =
            (fun _ => (none : Option (Var (p + 1)))) := by
          funext x; simp [Leap.EndStatement.liftFree]
        rw [hφ0] at hb₀
        have hpb' : PiBodyAt L.nodes cd.ty (p) b' := by
          cases hq' : p with
          | zero => rw [← hq0 hq']; exact .zero hnd₀
          | succ q' => exact piBodyAt_step (hqb q' hq') hnd₀
        have hbEq : b' = b := piBodyAt_unique hpb' hpb
        subst hbEq
        exact ⟨_, hb₀⟩
      | succ rem' ihR =>
        intro q hrem hq e₀ Ξ₀ hq0 hqb hd₀
        rw [tailPi_step Θc retc (Nat.zero_le _) (by omega)] at hd₀
        obtain ⟨_, b', hnd₀, _, hb₀⟩ := exprDenotes_pi_node hd₀
        have hφ0 : Leap.EndStatement.liftFree (fun _ => (none : Option (Var q))) =
            (fun _ => (none : Option (Var (q + 1)))) := by
          funext x; simp [Leap.EndStatement.liftFree]
        rw [hφ0] at hb₀
        refine ihR (q + 1) (by omega) (by omega) b' (Ξ₀.snocVar _) (fun h => by omega)
          (fun q' hq' => ?_) hb₀
        rcases (show q' = q by omega) with rfl
        cases q' with
        | zero => rw [← hq0 rfl]; exact .zero hnd₀
        | succ q'' => exact piBodyAt_step (hqb q'' rfl) hnd₀
    exact hrec (p - q) q rfl hq
  obtain ⟨Ξ₁, hbDen⟩ := hpeel 0 (Nat.zero_le _) cd.ty .nil (fun _ => rfl) (fun _ h => by omega)
    (by rw [tailPi_eq_pi]; exact hdenC')
  exact exprDenotes_not_mentions_avoids hbDen (fun _ => rfl) (i := 0) (by omega) (by
    have hv : (⟨p + 1 - 1 - 0, by omega⟩ : Var (p + 1)) =
        Fin.last (p) := Fin.ext (by simp)
    rw [hv]; exact hTailMc)

private def FieldPrefix
    {L : LogicalWorld} {m : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 m)
    (s' : Expr L.ζ L.ps.length m)
    {ι : IndSig} {η : Head L.ζ (.inductive ι)} {sSort : Fin ι.nsorts}
    (dec : IndBlockDecor L.E η) (c : Fin (ι.nctors sSort))
    (hi : IsEmpty (Fin (ι.nindices sSort)))
    (lsFun : Fin ι.nlevels → Level L.ps.length)
    (ps_raw : Fin ι.nparams → Expr L.ζ L.ps.length m)
    (f : Nat) (sub : Subst L.ζ L.ps.length (ι.nparams + f) m) : Prop :=
  let arity := ι.allCtorArity (.inl sSort) c
  let perm := dec.ctorPerm (.inl sSort) c
  (∀ p : Fin ι.nparams, sub ⟨p.val, by have := p.isLt; omega⟩ = ps_raw p) ∧
  (∀ (j : Nat) (hjf : j < f) (hja : j < arity), SrcFieldUsed dec sSort c j →
    ∃ v_j : Level L.ps.length,
      Metalean.Checker.Value.GenericProjOK L.E η (Head.here.map L.pre.sigs) sSort c hi lsFun v_j
        (splitFields (perm.toMeta ⟨j, hja⟩)) ∧
      L.E[Γ] ⊢ sub ⟨ι.nparams + j, by omega⟩ ≡
        Metalean.Checker.Value.canonicalProjTerm L.E η (Head.here.map L.pre.sigs) sSort c hi lsFun v_j
          ps_raw (splitFields (perm.toMeta ⟨j, hja⟩)) s' :
        (Metalean.Checker.Value.canonicalProjMotive L.E η (Head.here.map L.pre.sigs) sSort c hi lsFun
          ps_raw (splitFields (perm.toMeta ⟨j, hja⟩))).inst s')

private theorem fieldPrefix_support
    {L : LogicalWorld} {m : Nat} {Γ : Metalean.Ctx L.ζ L.ps.length 0 m}
    {s' : Expr L.ζ L.ps.length m}
    {ι : IndSig} {η : Head L.ζ (.inductive ι)} {sSort : Fin ι.nsorts}
    {dec : IndBlockDecor L.E η} {c : Fin (ι.nctors sSort)}
    {hi : IsEmpty (Fin (ι.nindices sSort))}
    {lsFun : Fin ι.nlevels → Level L.ps.length}
    {ps_raw : Fin ι.nparams → Expr L.ζ L.ps.length m}
    {cd : DeclInfo} {Pw : Metalean.Ctx L.ζ ι.nlevels 0 ι.nparams}
    {ΘL : Metalean.Ctx L.ζ L.ps.length 0 (ι.nparams + ι.allCtorArity (.inl sSort) c)}
    (hΓ : L.E[Γ] ⊢ ok)
    (hps_raw : ∀ p, L.E[Γ] ⊢ ps_raw p : (L.E.get η).block.paramType lsFun ps_raw p)
    (hps_wf : L.E[Γ] ⊢ ps_raw ⊣ (L.E.get η).block.params{lsFun})
    (hΘL_eq : ΘL = Pw{lsFun} ++ (dec.srcFields (.inl sSort) c){lsFun})
    (hRawUsesF : ∀ (f : Nat) (_ : f < ι.allCtorArity (.inl sSort) c),
      Leap.SessionTheory.RawUses Layered.Session.index (Layered.Session.nodesV L.nodes) cd.ty ι.nparams f ↔
        SrcFieldUsed dec sSort c f)
    (hSupp : ∀ j : Fin (ι.allCtorArity (.inl sSort) c),
      Leap.SessionTheory.SupportConv Layered.Session.index L.E (Layered.Session.nodesV L.nodes) cd.ty
        ((L.E.get η).block.params ++ dec.srcFields (.inl sSort) c)
        ((L.E.get η).block.params ++ Leap.SessionTheory.posFields L.E η (.inl sSort) c)
        (dec.ctorPerm (.inl sSort) c) (ι.allCtorNfields (.inl sSort) c) j)
    {f : Nat} (hf : f < ι.allCtorArity (.inl sSort) c)
    {sub : Subst L.ζ L.ps.length (ι.nparams + f) m}
    (hSt : FieldPrefix Γ s' dec c hi lsFun ps_raw f sub)
    (ih : ∀ (j : Nat) (hj : j < f) (hja : j < ι.allCtorArity (.inl sSort) c)
      {sub_j : Subst L.ζ L.ps.length (ι.nparams + j) m},
      FieldPrefix Γ s' dec c hi lsFun ps_raw j sub_j →
      ∃ u : Level L.ps.length, L.E[Γ] ⊢ (ΘL.entry (p := ι.nparams + j) (by omega) (by omega)).subst sub_j ≡
        (Metalean.Checker.Value.canonicalProjMotive L.E η (Head.here.map L.pre.sigs) sSort c hi lsFun
          ps_raw (splitFields ((dec.ctorPerm (.inl sSort) c).toMeta ⟨j, hja⟩))).inst s' : .sort u) :
  let perm := dec.ctorPerm (.inl sSort) c
  ∃ ρ : Subst L.ζ L.ps.length (ι.nparams + (perm.toMeta ⟨f, hf⟩).val) m,
    (∀ (u_f : Level L.ps.length) {T : Expr L.ζ L.ps.length m},
      (L.E[Γ] ⊢ (Metalean.Ctx.entry (p := ι.nparams + (perm.toMeta ⟨f, hf⟩).val)
        ((((L.E.get η).block.ctors sSort c).fieldTele (L.E.get η).block η lsFun .var).castEnd (Nat.add_assoc ..))
        (by omega) (Nat.add_lt_add_left (perm.toMeta ⟨f, hf⟩).isLt ι.nparams)).subst ρ ≡ T : .sort u_f) →
      L.E[Γ] ⊢ (ΘL.entry (p := ι.nparams + f) (by omega) (by omega)).subst sub ≡ T : .sort u_f) ∧
    (∀ (p : Fin ι.nparams) (w : Var (ι.nparams + (perm.toMeta ⟨f, hf⟩).val)), w.val = p.val →
      ∃ Tv, L.E[Γ] ⊢ ps_raw p ≡ ρ w : Tv) ∧
    (∀ (j : Nat) (hj : j < (perm.toMeta ⟨f, hf⟩).val) (_ : j < (ι.ctors sSort c).nfields),
      ((((L.E.get η).block.params ++ Leap.SessionTheory.posFields L.E η (.inl sSort) c).entry
        (p := ι.nparams + (perm.toMeta ⟨f, hf⟩).val) (Nat.zero_le _)
        (by have := (perm.toMeta ⟨f, hf⟩).isLt; omega)).mentions ⟨ι.nparams + j, by omega⟩ = true) →
      ∀ (e T : Expr L.ζ L.ps.length m),
        (∀ (hlt : (perm.toLean ⟨j, by have := (perm.toMeta ⟨f, hf⟩).isLt; omega⟩).val < f),
          L.E[Γ] ⊢ sub ⟨ι.nparams + (perm.toLean ⟨j, by have := (perm.toMeta ⟨f, hf⟩).isLt; omega⟩).val, by omega⟩ ≡
            e : T) →
      ∀ (w : Var (ι.nparams + (perm.toMeta ⟨f, hf⟩).val)), w.val = ι.nparams + j →
        ∃ Tv, L.E[Γ] ⊢ e ≡ ρ w : Tv) := by
  intro perm
  let arity := ι.allCtorArity (.inl sSort) c
  let srcF := (dec.srcFields (.inl sSort) c){lsFun}
  let State := fun (f : Nat) (_ : f ≤ arity) => FieldPrefix Γ s' dec c hi lsFun ps_raw f
  -- The written domain of `f` read through `sub` is its positional domain read through the support.
  obtain ⟨ρ, hρp, hρm, hConv⟩ := Layered.Nbe.supportConv_subst (hSupp ⟨f, hf⟩) lsFun sub (fun v hv => by
    rw [Layered.Nbe.support_prefix_get, Expr.instL_rename, Expr.rename_subst]
    have hvlt := v.isLt
    by_cases hvp : v.val < ι.nparams
    · have hv := hvp
      have hsv : sub v = ps_raw ⟨v.val, hv⟩ := hSt.1 ⟨v.val, hv⟩
      have hpv := hps_wf ⟨v.val, hv⟩
      rw [Ctx.get_eq_entry_rename _ _ v.val hv rfl, ← Ctx.entry_instL, Expr.rename_subst] at hpv
      rw [Ctx.entry_append_left _ _ (Nat.zero_le _) hv, hsv]
      convert hpv using 2
      funext w
      exact hSt.1 ⟨w.val, by omega⟩
    · have hv := hv.resolve_left hvp
      have hjf : v.val - ι.nparams < f := Layered.Nbe.rawSupport_lt hv
      have hvj : v.val = ι.nparams + (v.val - ι.nparams) := by omega
      have hused : SrcFieldUsed dec sSort c (v.val - ι.nparams) :=
        (hRawUsesF _ (by omega)).mp (Layered.Nbe.rawUses_of_rawSupport hv)
      obtain ⟨v_j, _, hsubJ⟩ := hSt.2 (v.val - ι.nparams) hjf (by omega) hused
      let sub_j : Subst L.ζ L.ps.length (ι.nparams + (v.val - ι.nparams)) m :=
        fun w => sub ⟨w.val, by omega⟩
      have hSt_j : State (v.val - ι.nparams) (by omega) sub_j :=
        ⟨fun q => hSt.1 q, fun j' hj' hja hu => hSt.2 j' (by omega) hja hu⟩
      obtain ⟨_, hDj⟩ := ih (v.val - ι.nparams) hjf (by omega) hSt_j
      have hty := Defeq.defeqDF hDj.symm hsubJ.left
      have hvEq : v = ⟨ι.nparams + (v.val - ι.nparams), by omega⟩ := Fin.ext hvj
      have hEntJ : ΘL.entry (p := ι.nparams + (v.val - ι.nparams)) (by omega) (by omega) =
          ((((L.E.get η).block.params ++ dec.srcFields (.inl sSort) c).entry (p := v.val) (Nat.zero_le _)
            (by omega)){lsFun}).rename (fun w : Var v.val => ⟨w.val, by omega⟩) := by
        rw [hΘL_eq, Ctx.entry_append_right _ _ (by omega) (by omega) (by omega),
          Ctx.entry_append_right _ _ (by omega) (by omega) (by omega), Ctx.entry_instL]
        have hcast : ∀ {p₁ p₂ : Nat} (heq : p₁ = p₂) (h1 : ι.nparams ≤ p₁) (h2 : p₁ < ι.nparams + arity),
            (srcF.entry (p := p₁) h1 h2) =
              (srcF.entry (p := p₂) (heq ▸ h1) (heq ▸ h2)).rename (fun w : Var p₂ => ⟨w.val, by omega⟩) := by
          rintro _ _ rfl _ _; exact (Expr.rename_id _).symm
        exact hcast hvj.symm (by omega) (by omega)
      rw [hEntJ, Expr.rename_subst] at hty
      convert hty using 2
      funext w
      rfl)
  have hPWEnt : (((L.E.get η).block.params ++ dec.srcFields (.inl sSort) c).entry (p := ι.nparams + f)
      (Nat.zero_le _) (by omega)){lsFun} = ΘL.entry (p := ι.nparams + f) (by omega) (by omega) := by
    rw [hΘL_eq, Ctx.entry_append_right _ _ (by omega) (by omega) (by omega),
      Ctx.entry_append_right _ _ (by omega) (by omega) (by omega), Ctx.entry_instL]
  have hPosEnt : (((L.E.get η).block.params ++ Leap.SessionTheory.posFields L.E η (.inl sSort) c).entry
      (p := ι.nparams + (perm.toMeta ⟨f, hf⟩).val) (Nat.zero_le _)
      (by have := (perm.toMeta ⟨f, hf⟩).isLt; omega)){lsFun} =
      Metalean.Ctx.entry (p := ι.nparams + (perm.toMeta ⟨f, hf⟩).val)
        ((((L.E.get η).block.ctors sSort c).fieldTele (L.E.get η).block η lsFun .var).castEnd (Nat.add_assoc ..))
        (by omega) (Nat.add_lt_add_left (perm.toMeta ⟨f, hf⟩).isLt ι.nparams) := by
    rw [Ctx.entry_append_right _ _ (by omega) (by omega) (by omega), Ctx.entry_instL,
      Layered.Nbe.posFields_instL]
  rw [hPWEnt, hPosEnt] at hConv
  have hToConv : ∀ (u_f : Level L.ps.length) {T : Expr L.ζ L.ps.length m},
      (L.E[Γ] ⊢ (Metalean.Ctx.entry (p := ι.nparams + (perm.toMeta ⟨f, hf⟩).val)
        ((((L.E.get η).block.ctors sSort c).fieldTele (L.E.get η).block η lsFun .var).castEnd (Nat.add_assoc ..))
        (by omega) (Nat.add_lt_add_left (perm.toMeta ⟨f, hf⟩).isLt ι.nparams)).subst ρ ≡ T : .sort u_f) →
      L.E[Γ] ⊢ (ΘL.entry (p := ι.nparams + f) (by omega) (by omega)).subst sub ≡ T : .sort u_f :=
    fun u_f T h => (typeEq_defeq_at_pt L.hE hΓ hConv.symm h.left).symm.trans h
  have hρP' : ∀ (p : Fin ι.nparams) (w : Var (ι.nparams + (perm.toMeta ⟨f, hf⟩).val)), w.val = p.val →
      ∃ Tv, L.E[Γ] ⊢ ps_raw p ≡ ρ w : Tv := by
    intro p w hw
    have h1 : ρ w = ps_raw p := (hρp w (by omega)).trans (by
      have := hSt.1 p
      convert this using 2
      exact Fin.ext hw)
    rw [h1]
    exact ⟨_, hps_raw p⟩
  have hρF' : ∀ (j : Nat) (hj : j < (perm.toMeta ⟨f, hf⟩).val) (hjn : j < (ι.ctors sSort c).nfields),
      ((((L.E.get η).block.params ++ Leap.SessionTheory.posFields L.E η (.inl sSort) c).entry
        (p := ι.nparams + (perm.toMeta ⟨f, hf⟩).val) (Nat.zero_le _)
        (by have := (perm.toMeta ⟨f, hf⟩).isLt; omega)).mentions ⟨ι.nparams + j, by omega⟩ = true) →
      ∀ (e T : Expr L.ζ L.ps.length m),
        (∀ (hlt : (perm.toLean ⟨j, by have := (perm.toMeta ⟨f, hf⟩).isLt; omega⟩).val < f),
          L.E[Γ] ⊢ sub ⟨ι.nparams + (perm.toLean ⟨j, by have := (perm.toMeta ⟨f, hf⟩).isLt; omega⟩).val, by omega⟩ ≡
            e : T) →
      ∀ (w : Var (ι.nparams + (perm.toMeta ⟨f, hf⟩).val)), w.val = ι.nparams + j →
        ∃ Tv, L.E[Γ] ⊢ e ≡ ρ w : Tv := by
    intro j hj hjn hm e T hsubJ w hw
    obtain ⟨hlt, -, hρ⟩ := hρm j hj hjn hm
    have h1 : ρ w = sub ⟨ι.nparams + (perm.toLean ⟨j, by have := (perm.toMeta ⟨f, hf⟩).isLt; omega⟩).val,
        Nat.add_lt_add_left hlt _⟩ :=
      (congrArg ρ (Fin.ext hw)).trans hρ
    rw [h1]
    exact ⟨_, (hsubJ hlt).symm⟩
  exact ⟨ρ, hToConv, hρP', hρF'⟩

private theorem fieldPrefix_domain {W : World} {g : GenContextC} {K : Std.U32 → Prop}
    {L : LogicalWorld} {m : Nat} {Γ : Metalean.Ctx L.ζ L.ps.length 0 m}
    {s' : Expr L.ζ L.ps.length m}
    {ι : IndSig} {η : Head L.ζ (.inductive ι)} {sSort : Fin ι.nsorts}
    {dec : IndBlockDecor L.E η} {c : Fin (ι.nctors sSort)}
    {hi : IsEmpty (Fin (ι.nindices sSort))}
    {lsFun : Fin ι.nlevels → Level L.ps.length}
    {ps_raw : Fin ι.nparams → Expr L.ζ L.ps.length m}
    {cd : DeclInfo} {Pw : Metalean.Ctx L.ζ ι.nlevels 0 ι.nparams}
    {ΘL : Metalean.Ctx L.ζ L.ps.length 0 (ι.nparams + ι.allCtorArity (.inl sSort) c)}
    (hL : WorldAgreesC W g K L) (hΓ : L.E[Γ] ⊢ ok)
    (hs_ind : L.E[Γ] ⊢ s' : .ind η sSort lsFun ps_raw hi.elim)
    (hps_raw : ∀ p, L.E[Γ] ⊢ ps_raw p : (L.E.get η).block.paramType lsFun ps_raw p)
    (hps_wf : L.E[Γ] ⊢ ps_raw ⊣ (L.E.get η).block.params{lsFun})
    (hdec : L.B.indDecor η = some dec)
    (hc_uniq : ∀ c' : Fin (ι.nctors sSort), c' = c)
    (hlv0 : (L.E.get η).block.level = .zero)
    (hΘL_eq : ΘL = Pw{lsFun} ++ (dec.srcFields (.inl sSort) c){lsFun})
    (hRawUsesF : ∀ (f : Nat) (_ : f < ι.allCtorArity (.inl sSort) c),
      Leap.SessionTheory.RawUses Layered.Session.index (Layered.Session.nodesV L.nodes) cd.ty ι.nparams f ↔
        SrcFieldUsed dec sSort c f)
    (hSupp : ∀ j : Fin (ι.allCtorArity (.inl sSort) c),
      Leap.SessionTheory.SupportConv Layered.Session.index L.E (Layered.Session.nodesV L.nodes) cd.ty
        ((L.E.get η).block.params ++ dec.srcFields (.inl sSort) c)
        ((L.E.get η).block.params ++ Leap.SessionTheory.posFields L.E η (.inl sSort) c)
        (dec.ctorPerm (.inl sSort) c) (ι.allCtorNfields (.inl sSort) c) j) :
  let arity := ι.allCtorArity (.inl sSort) c
  let perm := dec.ctorPerm (.inl sSort) c
  ∀ {f} (hf : f < arity) {sub}, FieldPrefix Γ s' dec c hi lsFun ps_raw f sub →
    let fIdx := splitFields (perm.toMeta ⟨f, hf⟩)
    ∃ u_f : Level L.ps.length,
      (L.E[(L.E.get η).block.params{lsFun}.snoc (.ind η sSort lsFun Subst.id hi.elim)] ⊢
        Metalean.Checker.Value.canonicalProjMotive L.E η (Head.here.map L.pre.sigs) sSort c hi lsFun
          Subst.id fIdx : .sort u_f) ∧
      (match fIdx with
       | .inl fd => u_f = (((L.E.get η).block.ctors sSort c).ordinary fd).level{lsFun}
       | .inr _ => True) ∧
      (match fIdx with
       | .inl fd =>
         ∀ (j : Fin (ι.ctors sSort c).nfields) (_ : j.val < fd.val),
           ((((L.E.get η).block.ctors sSort c).ordinary fd).type.mentions ⟨ι.nparams + j.val, by omega⟩ = true) →
           Metalean.Checker.Value.GenericProjOK L.E η (Head.here.map L.pre.sigs) sSort c hi lsFun
             (((L.E.get η).block.ctors sSort c).ordinary j).level{lsFun} (.inl j)
       | .inr r =>
         ∀ (j : Fin (ι.ctors sSort c).nfields),
           ((Metalean.Checker.Value.recFieldBaseType L.E η sSort c r).mentions ⟨ι.nparams + j.val, by omega⟩ = true) →
           Metalean.Checker.Value.GenericProjOK L.E η (Head.here.map L.pre.sigs) sSort c hi lsFun
             (((L.E.get η).block.ctors sSort c).ordinary j).level{lsFun} (.inl j)) ∧
      (L.E[Γ] ⊢ (ΘL.entry (p := ι.nparams + f) (by omega) (by omega)).subst sub ≡
        (Metalean.Checker.Value.canonicalProjMotive L.E η (Head.here.map L.pre.sigs) sSort c hi lsFun
          ps_raw fIdx).inst s' : .sort u_f) := by
  intro arity perm f
  let State := fun (f : Nat) (_ : f ≤ arity) => FieldPrefix Γ s' dec c hi lsFun ps_raw f
  induction f using Nat.strong_induction_on with
  | _ f ihf =>
  intro hf sub hSt fIdx
  have hEar := perm_support_earlier_used hRawUsesF ⟨f, hf⟩ (hSupp ⟨f, hf⟩)
  obtain ⟨ρ, hToConv, hρP', hρF'⟩ :=
    fieldPrefix_support hΓ hps_raw hps_wf hΘL_eq hRawUsesF hSupp hf hSt
      (fun j hj hja _ hStj => by
        obtain ⟨u, _, _, _, h⟩ := ihf j hj hja hStj
        exact ⟨u, h⟩)
  have hArity : arity = (ι.ctors sSort c).nfields + (ι.ctors sSort c).nrecFields := rfl
  -- Build `hearlier` for `propProjMotiveOK` and `GenericProjOK.mk_of_earlier`!
  have hordGP : ∀ (j : Fin (ι.ctors sSort c).nfields)
      (hjm : (perm.toLean ⟨j.val, by have := j.isLt; omega⟩).val < f ∧
        SrcFieldUsed dec sSort c (perm.toLean ⟨j.val, by have := j.isLt; omega⟩).val),
      Metalean.Checker.Value.GenericProjOK L.E η (Head.here.map L.pre.sigs) sSort c hi lsFun
        (((L.E.get η).block.ctors sSort c).ordinary j).level{lsFun} (.inl j) ∧
      L.E[Γ] ⊢ sub ⟨ι.nparams + (perm.toLean ⟨j.val, by have := j.isLt; omega⟩).val, by omega⟩ ≡
        Metalean.Checker.Value.canonicalProjTerm L.E η (Head.here.map L.pre.sigs) sSort c hi lsFun
          (((L.E.get η).block.ctors sSort c).ordinary j).level{lsFun}
          ps_raw (.inl j) s' :
        (Metalean.Checker.Value.canonicalProjMotive L.E η (Head.here.map L.pre.sigs) sSort c hi lsFun
          ps_raw (.inl j)).inst s' := by
    intro j ⟨hjmLt, hjmUsed⟩
    let jm := perm.toLean ⟨j.val, by have := j.isLt; omega⟩
    obtain ⟨v_j, hGP_j, hsub_j⟩ := hSt.2 jm.val hjmLt jm.isLt hjmUsed
    have hsf_j : splitFields (perm.toMeta jm) = .inl j := by
      have h1 : perm.toMeta jm = ⟨j.val, by have := j.isLt; omega⟩ := perm.right_inv _
      simp [splitFields, h1, j.isLt]
    rw [hsf_j] at hGP_j hsub_j
    have hvEq : v_j = (((L.E.get η).block.ctors sSort c).ordinary j).level{lsFun} := by
      cases hGP_j with
      | inl _ _ _ hmotive_j _ _ =>
        let sub_m : Subst L.ζ L.ps.length (ι.nparams + jm.val) m := fun w => sub ⟨w.val, by omega⟩
        have hSt_m : State jm.val (by omega) sub_m :=
          ⟨fun q => hSt.1 q, fun j' hj' hja hu => hSt.2 j' (by omega) hja hu⟩
        obtain ⟨u_m, hmot_m, hu_m, -⟩ := ihf jm.val hjmLt jm.isLt hSt_m
        have hjmM : (⟨jm.val, jm.isLt⟩ : Fin arity) = jm := rfl
        simp only [hjmM, hsf_j] at hmot_m hu_m
        have hm2 := hu_m ▸ hmot_m
        have hΓ₀ := generic_ctx_wf_pt (η := η) L.hE lsFun
        have hind₀ : L.E[(L.E.get η).block.params{lsFun}] ⊢ .ind η sSort lsFun Subst.id hi.elim :
            .sort (L.E.get η).block.level{lsFun} :=
          .indDF (generic_ps_typed_pt L.hE lsFun) hi.elim
        exact TypeEq.sort_inj L.hE (hΓ₀.snoc ⟨_, hind₀⟩)
          (Defeq.uniqTy L.hE (hΓ₀.snoc ⟨_, hind₀⟩) hmotive_j hm2)
    subst hvEq
    exact ⟨hGP_j, hsub_j⟩
  -- First get `u_f`, `hmotive`, `hearlier` from `hL.propProjMotiveOK`!
  have hPM := hL.propProjMotiveOK η dec hdec sSort c hi lsFun ⟨f, hf⟩ hlv0 hc_uniq
  dsimp only at hPM
  simp only [show dec.ctorPerm (.inl sSort) c = perm from rfl,
    show splitFields (perm.toMeta ⟨f, hf⟩) = fIdx from rfl] at hPM
  -- The earlier written fields a later one mentions have their projection certificates.
  have hearlD : ∀ (j : Nat) (hjg : j < f) (f' : Fin (ι.ctors sSort c).nfields),
      splitFields (perm.toMeta ⟨j, by omega⟩) = .inl f' →
      Leap.EndStatement.SrcFieldMentioned (dec.srcFields (.inl sSort) c) j →
      Metalean.Checker.Value.GenericProjOK L.E η (Head.here.map L.pre.sigs) sSort c hi lsFun
        ((((L.E.get η).block.ctors sSort c).ordinary f').level{lsFun}) (.inl f') := by
    intro j hjg f' hsplit hment
    have hmeta : perm.toMeta ⟨j, by omega⟩ = ⟨f'.val, by have := f'.isLt; omega⟩ := by
      dsimp only [splitFields] at hsplit
      split at hsplit
      · rename_i hlt
        simp only [Sum.inl.injEq] at hsplit
        exact Fin.ext (by rw [← hsplit])
      · cases hsplit
    have hlean : perm.toLean ⟨f'.val, by have := f'.isLt; omega⟩ = ⟨j, by omega⟩ := by
      rw [← hmeta]; exact perm.left_inv _
    exact (hordGP f' ⟨by rw [hlean]; exact hjg, by rw [hlean]; exact hment⟩).1
  -- Identify the two sides of the support conversion with the written telescope and the canonical fields.
  -- Now rewrite `fieldTele.castEnd.entry (a + perm.toMeta f)` via `fieldTele_castEnd_entry`!
  have hfe := fieldTele_castEnd_entry (E := L.E) η sSort c lsFun (perm.toMeta ⟨f, hf⟩)
  -- General helper: substitute `(ps_raw, s')` into `hmotive`!
  have hsubstMotive : ∀ (u_f : Level L.ps.length),
      (L.E[(L.E.get η).block.params{lsFun}.snoc (.ind η sSort lsFun Subst.id hi.elim)] ⊢
        Metalean.Checker.Value.canonicalProjMotive L.E η (Head.here.map L.pre.sigs) sSort c hi lsFun
          Subst.id fIdx : .sort u_f) →
      L.E[Γ] ⊢ (Metalean.Checker.Value.canonicalProjMotive L.E η (Head.here.map L.pre.sigs) sSort c hi lsFun
          ps_raw fIdx).inst s' : .sort u_f := by
    intro u_f hm
    have hs_sub : L.E[Γ] ⊢ s' : (Expr.ind η sSort lsFun Subst.id hi.elim).subst ps_raw := by
      have heq : (Expr.ind η sSort lsFun Subst.id hi.elim).subst ps_raw =
          .ind η sSort lsFun ps_raw hi.elim := by
        simp only [Expr.subst_ind]; congr 1; exact funext fun x => hi.elim x
      rwa [heq]
    have hσ := SubstEq.extend hs_sub hps_wf
    have h1 := hm.substitution hσ
    have hty : (Metalean.Checker.Value.canonicalProjMotive L.E η (Head.here.map L.pre.sigs) sSort c hi lsFun
        Subst.id fIdx).subst (Subst.extend ps_raw s') =
        (Metalean.Checker.Value.canonicalProjMotive L.E η (Head.here.map L.pre.sigs) sSort c hi lsFun
          ps_raw fIdx).inst s' := by
      rw [← Expr.inst_subst_lift, Metalean.Checker.Value.canonicalProjMotive_subst]; rfl
    simpa [hty] using h1
  cases hfIdx : fIdx with
  | inl fd =>
    have hltM : (perm.toMeta ⟨f, hf⟩).val < (ι.ctors sSort c).nfields := by
      dsimp only [fIdx, splitFields] at hfIdx
      split at hfIdx <;> [assumption; cases hfIdx]
    have hfdVal : fd = ⟨(perm.toMeta ⟨f, hf⟩).val, hltM⟩ := by
      dsimp only [fIdx, splitFields] at hfIdx
      simp only [hltM, ↓reduceDIte, Sum.inl.injEq] at hfIdx
      exact hfIdx.symm
    subst hfdVal
    dsimp only at hEar
    rw [show splitFields (perm.toMeta ⟨f, hf⟩) = fIdx from rfl, hfIdx] at hEar
    have hPMf := hPM
    rw [hfIdx] at hPMf
    have hearl : ∀ (j : Fin (ι.ctors sSort c).nfields) (hjf : j.val < (perm.toMeta ⟨f, hf⟩).val),
        ((((L.E.get η).block.ctors sSort c).ordinary ⟨(perm.toMeta ⟨f, hf⟩).val, hltM⟩).type.mentions
          ⟨ι.nparams + j.val, Nat.add_lt_add_left hjf ι.nparams⟩ = true) →
        Metalean.Checker.Value.GenericProjOK L.E η (Head.here.map L.pre.sigs) sSort c hi lsFun
          (((L.E.get η).block.ctors sSort c).ordinary j).level{lsFun} (.inl j) := by
      intro j hltj hment
      exact (hordGP j ⟨(hEar j hltj hment).1, (hEar j hltj hment).2.1⟩).1
    have hmotive := hPMf hearlD
    have hMotiveInst := hsubstMotive _ (by simpa [hfIdx] using hmotive)
    rw [hfIdx] at hMotiveInst
    refine ⟨_, hmotive, rfl, hearl, hToConv _ ?_⟩
    -- Equate `(canonicalOrdProjMotive ...).inst s'` with `((ordinary fd).type{lsFun}).subst _` via `subst_congr_of_mentions`!
    have hfe' : Metalean.Ctx.entry (p := ι.nparams + (perm.toMeta ⟨f, hf⟩).val)
        ((((L.E.get η).block.ctors sSort c).fieldTele (L.E.get η).block η lsFun .var).castEnd (Nat.add_assoc ..))
        (Nat.le_add_right _ _) (Nat.add_lt_add_left (perm.toMeta ⟨f, hf⟩).isLt ι.nparams) =
        (((L.E.get η).block.ctors sSort c).ordinary ⟨(perm.toMeta ⟨f, hf⟩).val, hltM⟩).type{lsFun} := by
      simpa [hltM] using hfe
    rw [hfe']
    have hMotiveUnfold : (Metalean.Checker.Value.canonicalProjMotive L.E η (Head.here.map L.pre.sigs)
          sSort c hi lsFun ps_raw (.inl ⟨(perm.toMeta ⟨f, hf⟩).val, hltM⟩)).inst s' =
        ((((L.E.get η).block.ctors sSort c).ordinary ⟨(perm.toMeta ⟨f, hf⟩).val, hltM⟩).type{lsFun}).subst
          (Fin.append ps_raw fun j : Fin (perm.toMeta ⟨f, hf⟩).val =>
            if (((L.E.get η).block.ctors sSort c).ordinary ⟨(perm.toMeta ⟨f, hf⟩).val, hltM⟩).type.mentions
                ⟨ι.nparams + j.val, Nat.add_lt_add_left j.isLt ι.nparams⟩ = true then
              Metalean.Checker.Value.canonicalProjTerm L.E η (Head.here.map L.pre.sigs) sSort c hi lsFun
                (((L.E.get η).block.ctors sSort c).ordinary (j.castLE hltM.le)).level{lsFun} ps_raw
                (.inl (j.castLE hltM.le)) s'
            else s') := by
      unfold Metalean.Checker.Value.canonicalProjMotive Metalean.Checker.Value.canonicalOrdProjMotive
      rw [Expr.inst, Expr.subst_subst]
      congr 1; funext v
      cases v using Fin.addCases with
      | left p => simp only [Subst.comp, Fin.append_left, Expr.wk_subst_extend, Expr.subst_id]
      | right j =>
        simp only [Subst.comp, Fin.append_right]
        split
        · change (Metalean.Checker.Value.canonicalProjTerm L.E η (Head.here.map L.pre.sigs) sSort c hi lsFun
            (((L.E.get η).block.ctors sSort c).ordinary (j.castLE hltM.le)).level{lsFun}
            (fun p => (ps_raw p).wk) (.inl (j.castLE hltM.le)) (.var (Fin.last m))).subst (Subst.id.extend s') = _
          rw [Metalean.Checker.Value.canonicalProjTerm_subst]
          simp only [Expr.subst_var, Subst.extend_last]
          congr 1; funext p; exact Expr.inst_wk (ps_raw p) s'
        · simp [Expr.subst_var, Subst.extend_last]
    rw [hMotiveUnfold] at hMotiveInst ⊢
    refine (subst_congr_of_mentions L.hE hΓ hMotiveInst fun v hv => ?_).symm
    rw [Expr.mentions_instL] at hv
    cases v using Fin.addCases with
    | left p =>
      simp only [Fin.append_left]
      exact hρP' p _ (by simp)
    | right j =>
      have hment : (((L.E.get η).block.ctors sSort c).ordinary ⟨(perm.toMeta ⟨f, hf⟩).val, hltM⟩).type.mentions
          ⟨ι.nparams + j.val, Nat.add_lt_add_left j.isLt ι.nparams⟩ = true := by simpa [Fin.natAdd] using hv
      have hE' := hEar (j.castLE hltM.le) j.isLt hment
      have hsubJ := (hordGP (j.castLE hltM.le) ⟨hE'.1, hE'.2.1⟩).2
      simp only [Fin.append_right, hment, ↓reduceIte]
      exact hρF' j.val j.isLt (by omega) (hE'.2.2 j.isLt) _ _ (fun _ => hsubJ) _ (by simp)
  | inr r =>
    have hgeM : ¬ ((perm.toMeta ⟨f, hf⟩).val < (ι.ctors sSort c).nfields) := by
      dsimp only [fIdx, splitFields] at hfIdx
      split at hfIdx <;> [cases hfIdx; assumption]
    have hrVal : r = ⟨(perm.toMeta ⟨f, hf⟩).val - (ι.ctors sSort c).nfields, by
        have := (perm.toMeta ⟨f, hf⟩).isLt
        dsimp only [IndSig.allCtorArity, IndSig.allCtorNrecFields] at this ⊢; omega⟩ := by
      dsimp only [fIdx, splitFields] at hfIdx
      simp only [hgeM, ↓reduceDIte, Sum.inr.injEq] at hfIdx
      exact hfIdx.symm
    subst hrVal
    dsimp only at hEar
    rw [show splitFields (perm.toMeta ⟨f, hf⟩) = fIdx from rfl, hfIdx] at hEar
    rw [hfIdx] at hPM
    set r₀ : Fin (ι.ctors sSort c).nrecFields := ⟨(perm.toMeta ⟨f, hf⟩).val - (ι.ctors sSort c).nfields, by
      have := (perm.toMeta ⟨f, hf⟩).isLt; omega⟩
    have hearl : ∀ (j : Fin (ι.ctors sSort c).nfields),
        ((Metalean.Checker.Value.recFieldBaseType L.E η sSort c r₀).mentions ⟨ι.nparams + j.val, by omega⟩ = true) →
        Metalean.Checker.Value.GenericProjOK L.E η (Head.here.map L.pre.sigs) sSort c hi lsFun
          (((L.E.get η).block.ctors sSort c).ordinary j).level{lsFun} (.inl j) := by
      intro j hment
      exact (hordGP j ⟨(hEar j hment).1, (hEar j hment).2.1⟩).1
    obtain ⟨u_r, hmotive⟩ := hPM hearlD
    have hMotiveInst := hsubstMotive u_r (by simpa [hfIdx] using hmotive)
    rw [hfIdx] at hMotiveInst
    refine ⟨u_r, hmotive, trivial, hearl, hToConv u_r ?_⟩
    have hfe' : Metalean.Ctx.entry (p := ι.nparams + (perm.toMeta ⟨f, hf⟩).val)
        ((((L.E.get η).block.ctors sSort c).fieldTele (L.E.get η).block η lsFun .var).castEnd (Nat.add_assoc ..))
        (Nat.le_add_right _ _) (Nat.add_lt_add_left (perm.toMeta ⟨f, hf⟩).isLt ι.nparams) =
        (show ι.nparams + (ι.ctors sSort c).nfields + r₀.val = ι.nparams + (perm.toMeta ⟨f, hf⟩).val by dsimp [r₀]; omega) ▸
          ((Metalean.Checker.Value.recFieldBaseType L.E η sSort c r₀){lsFun}).wkN r₀.val := by
      simpa [hgeM] using hfe
    rw [hfe']
    have hcastSub : ∀ {a b : Nat} (heq : a = b) (e : Expr L.ζ L.ps.length a) (σ : Subst L.ζ L.ps.length b m),
        (heq ▸ e).subst σ = e.subst (fun v => σ ⟨v.val, heq ▸ v.isLt⟩) := by
      rintro _ _ rfl _ _; rfl
    rw [hcastSub, Expr.wkN_eq_rename, Expr.rename_subst]
    have hMotiveUnfold : (Metalean.Checker.Value.canonicalProjMotive L.E η (Head.here.map L.pre.sigs)
          sSort c hi lsFun ps_raw (.inr r₀)).inst s' =
        ((Metalean.Checker.Value.recFieldBaseType L.E η sSort c r₀){lsFun}).subst
          (Fin.append ps_raw fun j : Fin (ι.ctors sSort c).nfields =>
            if (Metalean.Checker.Value.recFieldBaseType L.E η sSort c r₀).mentions
                ⟨ι.nparams + j.val, by omega⟩ = true then
              Metalean.Checker.Value.canonicalProjTerm L.E η (Head.here.map L.pre.sigs) sSort c hi lsFun
                (((L.E.get η).block.ctors sSort c).ordinary j).level{lsFun} ps_raw (.inl j) s'
            else s') := by
      unfold Metalean.Checker.Value.canonicalProjMotive Metalean.Checker.Value.canonicalRecProjMotive
      rw [Expr.inst, Expr.subst_subst]
      congr 1; funext v
      cases v using Fin.addCases with
      | left p => simp only [Subst.comp, Fin.append_left, Expr.wk_subst_extend, Expr.subst_id]
      | right j =>
        simp only [Subst.comp, Fin.append_right]
        split
        · change (Metalean.Checker.Value.canonicalProjTerm L.E η (Head.here.map L.pre.sigs) sSort c hi lsFun
            (((L.E.get η).block.ctors sSort c).ordinary j).level{lsFun}
            (fun p => (ps_raw p).wk) (.inl j) (.var (Fin.last m))).subst (Subst.id.extend s') = _
          rw [Metalean.Checker.Value.canonicalProjTerm_subst]
          simp only [Expr.subst_var, Subst.extend_last]
          congr 1; funext p; exact Expr.inst_wk (ps_raw p) s'
        · simp [Expr.subst_var, Subst.extend_last]
    rw [hMotiveUnfold] at hMotiveInst ⊢
    refine (subst_congr_of_mentions L.hE hΓ hMotiveInst fun v hv => ?_).symm
    rw [Expr.mentions_instL] at hv
    cases v using Fin.addCases with
    | left p =>
      simp only [Fin.append_left, Subst.precomp]
      exact hρP' p _ (by simp [Ren.wkN])
    | right j =>
      have hment : (Metalean.Checker.Value.recFieldBaseType L.E η sSort c r₀).mentions
          ⟨ι.nparams + j.val, by omega⟩ = true := by simpa [Fin.natAdd] using hv
      have hE' := hEar j hment
      have hsubJ := (hordGP j ⟨hE'.1, hE'.2.1⟩).2
      simp only [Fin.append_right, hment, ↓reduceIte, Subst.precomp]
      have hjM : j.val < (perm.toMeta ⟨f, hf⟩).val := Nat.lt_of_lt_of_le j.isLt (Nat.le_of_not_lt hgeM)
      exact hρF' j.val hjM j.isLt (hE'.2.2 hjM) _ _ (fun _ => hsubJ) _ (by simp [Ren.wkN])

private theorem projFields_perm_aux {W : World} {g : GenContextC} {K : Std.U32 → Prop}
    {L : LogicalWorld} {m : Nat} {Γ : Metalean.Ctx L.ζ L.ps.length 0 m}
    {s' : Expr L.ζ L.ps.length m}
    {ι : IndSig} {η : Head L.ζ (.inductive ι)} {sSort : Fin ι.nsorts}
    {dec : IndBlockDecor L.E η} {c : Fin (ι.nctors sSort)}
    {hi : IsEmpty (Fin (ι.nindices sSort))}
    {lsFun : Fin ι.nlevels → Level L.ps.length}
    {ps_raw : Fin ι.nparams → Expr L.ζ L.ps.length m}
    {cd : DeclInfo} {Pw : Metalean.Ctx L.ζ ι.nlevels 0 ι.nparams}
    {ΘL : Metalean.Ctx L.ζ L.ps.length 0 (ι.nparams + ι.allCtorArity (.inl sSort) c)}
    {retL : Expr L.ζ L.ps.length (ι.nparams + ι.allCtorArity (.inl sSort) c)}
    {ρ : VarMap L.ζ L.ps.length m} {s : CVal} {n : Std.U32} {occI : Occurrence}
    {gr : Grade} {prop : Bool} {i : Nat}
    (hsRep : RepC W L Γ ρ s s')
    (hresI : L.B.resolve n = some occI)
    (hcoI : L.B.coord occI = some (.ind η sSort))
    (hL : WorldAgreesC W g K L) (hΓ : L.E[Γ] ⊢ ok)
    (hs_ind : L.E[Γ] ⊢ s' : .ind η sSort lsFun ps_raw hi.elim)
    (hps_raw : ∀ p, L.E[Γ] ⊢ ps_raw p : (L.E.get η).block.paramType lsFun ps_raw p)
    (hps_wf : L.E[Γ] ⊢ ps_raw ⊣ (L.E.get η).block.params{lsFun})
    (hdec : L.B.indDecor η = some dec)
    (hc_uniq : ∀ c' : Fin (ι.nctors sSort), c' = c)
    (hlv0 : (L.E.get η).block.level = .zero)
    (hΘL_eq : ΘL = Pw{lsFun} ++ (dec.srcFields (.inl sSort) c){lsFun})
    (hRawUsesF : ∀ (f : Nat) (_ : f < ι.allCtorArity (.inl sSort) c),
      Leap.SessionTheory.RawUses Layered.Session.index (Layered.Session.nodesV L.nodes) cd.ty ι.nparams f ↔
        SrcFieldUsed dec sSort c f)
    (hSupp : ∀ j : Fin (ι.allCtorArity (.inl sSort) c),
      Leap.SessionTheory.SupportConv Layered.Session.index L.E (Layered.Session.nodesV L.nodes) cd.ty
        ((L.E.get η).block.params ++ dec.srcFields (.inl sSort) c)
        ((L.E.get η).block.params ++ Leap.SessionTheory.posFields L.E η (.inl sSort) c)
        (dec.ctorPerm (.inl sSort) c) (ι.allCtorNfields (.inl sSort) c) j) :
  let arity := ι.allCtorArity (.inl sSort) c
  let perm := dec.ctorPerm (.inl sSort) c
  let HI := Metalean.Checker.Value.indHeadSpec L.E η sSort lsFun
  let State := fun (f : Nat) (_ : f ≤ arity) => FieldPrefix Γ s' dec c hi lsFun ps_raw f
  (prop = true ∨ gr = .io) →
  (gr = .io →
    ∃ (hlt : i < arity) (v_i : Level L.ps.length),
      Metalean.Checker.Value.GenericProjOK L.E η (Head.here.map L.pre.sigs) sSort c hi lsFun v_i
        (splitFields (perm.toMeta ⟨i, hlt⟩)) ∧
      PropProjTelescopeOK L.E (pre := L.pre) η sSort c hi lsFun dec i) →
  (∀ {m' : Nat} (σ : Subst L.ζ L.ps.length (ι.nparams + arity) m')
      (ps' : Fin ι.nparams → Expr L.ζ L.ps.length m'),
      (∀ p : Fin ι.nparams, σ ⟨p.val, by have := p.isLt; omega⟩ = ps' p) →
      retL.subst σ = HI.term.wkClosed.apps ps') →
  (L.E[Γ] ⊢ HI.term.wkClosed.apps ps_raw ≡ .ind η sSort lsFun ps_raw hi.elim : .sort .zero) →
  (∀ {f} (hf : f < arity), ¬ SrcFieldUsed dec sSort c f →
      ((tailPi ΘL retL (ι.nparams + f + 1) (by omega) (by omega)).mentions
        (Fin.last (ι.nparams + f)) = false) ∧
      (∀ b, PiBodyAt L.nodes cd.ty (ι.nparams + f) b → NodesAvoids L.nodes b 0)) →
  ∀ (Post : Expr L.ζ L.ps.length m → Prop)
      (_ : ∀ A B u, (L.E[Γ] ⊢ A ≡ B : .sort u) → Post A → Post B)
      (_ : ∀ (hf : i < arity) (sub : Subst L.ζ L.ps.length (ι.nparams + i) m),
        State i (Nat.le_of_lt hf) sub →
        Post ((tailPi ΘL retL (ι.nparams + i) (by omega) (by omega)).subst sub))
      (_ : ∀ (_ : arity ≤ i),
        Post (.ind η sSort lsFun ps_raw hi.elim)),
      ∀ (rem : Nat) (f : Nat) (_ : i - f = rem) (_ : f ≤ i) (hfa : f ≤ arity)
        (sub : Subst L.ζ L.ps.length (ι.nparams + f) m) (_ : State f hfa sub),
        ProjFieldsPermAux W L Γ ρ s n prop Post (some (cd.ty, ι.nparams, arity - f)) rem f
          ((tailPi ΘL retL (ι.nparams + f) (by omega) (by omega)).subst sub) := by
  intro arity perm HI State hprop_or_io hIO_data hretL_gen hIndApp0 hUnusedAvoid
  have hU := L.punitBlock
  have hState_pt : ∀ {f} (hf : f ≤ arity) {sub}, State f hf sub →
      PropProjTelescopeOK L.E (pre := L.pre) η sSort c hi lsFun dec f := by
    intro f hf sub hSt j hjf hjt hused
    obtain ⟨v_j, hGP_j, _⟩ := hSt.2 j hjf hjt hused
    exact ⟨v_j, hGP_j⟩
  have hState_dom := @fieldPrefix_domain W g _ L m Γ s' ι η sSort dec c hi lsFun ps_raw cd Pw ΘL
    hL hΓ hs_ind hps_raw hps_wf hdec hc_uniq hlv0 hΘL_eq hRawUsesF hSupp
  intro Post hPC hTermLt hTermGe rem
  induction rem with
  | zero =>
    intro f hrem hfi hfa sub hSt
    rcases (show f = i by omega) with rfl
    by_cases hlt : f < arity
    · exact hTermLt hlt sub hSt
    · rcases (show f = arity by omega) with rfl
      rw [tailPi_end, hretL_gen sub ps_raw hSt.1]
      exact hPC _ _ _ hIndApp0.symm (hTermGe (Nat.le_refl arity))
  | succ rem' ihR =>
    intro f hrem hfi hfa sub hSt
    by_cases hlt : f < arity
    · have hmEq : arity - f = (arity - 1 - f) + 1 := by omega
      rw [hmEq]
      intro D B hEqPi
      rw [tailPi_step ΘL retL (by omega) (by omega)] at hEqPi
      simp only [Expr.subst_forallE, Expr.forallE.injEq] at hEqPi
      obtain ⟨rfl, rfl⟩ := hEqPi
      set D_f := (ΘL.entry (p := ι.nparams + f) (by omega) (by omega)).subst sub
      set B_f := (tailPi ΘL retL (ι.nparams + f + 1) (by omega) (by omega)).subst sub.lift
      obtain ⟨u_f, hmotive_f, _, hearl_f, hDf_eq⟩ := hState_dom hlt hSt
      have hcastSubEq : ∀ {x y m' : Nat} (heq : x = y) (e : Expr L.ζ L.ps.length x)
          (σ : Subst L.ζ L.ps.length y m'),
          (heq ▸ e : Expr L.ζ L.ps.length y).subst σ =
          e.subst (fun v => σ ⟨v.val, heq ▸ v.isLt⟩) := by rintro _ _ _ rfl _ _; rfl
      have hUnusedStep : ¬ SrcFieldUsed dec sSort c f →
          (tailPi ΘL retL (ι.nparams + f + 1) (by omega) (by omega)).mentions (Fin.last (ι.nparams + f)) = false →
          ∃ T_next, B_f = T_next.wk ∧
            (arity - 1 - f = 0 → ∃ uN, L.E[Γ] ⊢ T_next : .sort uN) ∧
            ProjFieldsPermAux W L Γ ρ s n prop Post (some (cd.ty, ι.nparams, arity - 1 - f)) rem' (f + 1) T_next := by
        intro hnotUsed hTailM
        refine ⟨(tailPi ΘL retL (ι.nparams + f + 1) (by omega) (by omega)).subst (sub.extend (.sort .zero)),
          subst_extend_wk_of_not_mentions _ hTailM sub (.sort .zero), ?_, ?_⟩
        · intro hm0
          have hfLast : ι.nparams + f + 1 = ι.nparams + arity := by omega
          have hEq : (tailPi ΘL retL (ι.nparams + f + 1) (by omega) (by omega)).subst (sub.extend (.sort .zero)) =
              HI.term.wkClosed.apps ps_raw := by
            rw [tailPi_eq_end_pt ΘL retL (by omega) (by omega) hfLast]
            rw [hcastSubEq hfLast.symm retL (sub.extend (.sort .zero))]
            exact hretL_gen _ ps_raw (fun p => by
              have hcs : (⟨p.val, by have := p.isLt; omega⟩ : Var (ι.nparams + f + 1)) =
                  Fin.castSucc ⟨p.val, by have := p.isLt; omega⟩ := Fin.ext rfl
              rw [hcs, Subst.extend_castSucc]; exact hSt.1 p)
          rw [hEq]
          exact ⟨.zero, hIndApp0.left⟩
        · have hSt' : State (f + 1) (by omega) (sub.extend (.sort .zero)) := by
            refine ⟨fun p => ?_, fun j hjf hja hju => ?_⟩
            · have hcs : (⟨p.val, by have := p.isLt; omega⟩ : Var (ι.nparams + f + 1)) =
                  Fin.castSucc ⟨p.val, by have := p.isLt; omega⟩ := Fin.ext rfl
              exact (congrArg (sub.extend (.sort .zero)) hcs).trans
                (by rw [Subst.extend_castSucc]; exact hSt.1 p)
            · by_cases hjlt : j < f
              · have hval : (sub.extend (.sort .zero)) ⟨ι.nparams + j, by omega⟩ =
                    sub ⟨ι.nparams + j, by omega⟩ := by
                  have hcs : (⟨ι.nparams + j, by omega⟩ : Var (ι.nparams + f + 1)) =
                      Fin.castSucc ⟨ι.nparams + j, by omega⟩ := Fin.ext rfl
                  rw [hcs, Subst.extend_castSucc]
                rw [hval]
                exact hSt.2 j hjlt hja hju
              · rcases (show j = f by omega) with rfl
                exact absurd hju hnotUsed
          have hmEq' : arity - 1 - f = arity - (f + 1) := by omega
          rw [hmEq']
          exact ihR (f + 1) (by omega) (by omega) (by omega) (sub.extend (.sort .zero)) hSt'
      -- (1) `m' = 0 → ∃ uT, .forallE D_f B_f : .sort uT`
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro hm0
        have hfLast : ι.nparams + f + 1 = ι.nparams + arity := by omega
        have hBf_ind : B_f = (HI.term.wkClosed.apps ps_raw).wk := by
          dsimp only [B_f]
          rw [tailPi_eq_end_pt ΘL retL (by omega) (by omega) hfLast]
          rw [hcastSubEq hfLast.symm retL sub.lift]
          rw [hretL_gen _ (fun p => (ps_raw p).wk) (fun p => by
            have hcs : (⟨p.val, by have := p.isLt; omega⟩ : Var (ι.nparams + f + 1)) =
                Fin.castSucc ⟨p.val, by have := p.isLt; omega⟩ := Fin.ext rfl
            rw [hcs, Subst.lift_castSucc, hSt.1 p])]
          rw [apps_wk_pt]
          rfl
        have hBf_sort : L.E[Γ.snoc D_f] ⊢ B_f : .sort .zero := by
          rw [hBf_ind]; exact hIndApp0.left.wk D_f
        have hDf_left : L.E[Γ] ⊢ D_f : .sort u_f := hDf_eq.left
        rw [tailPi_step ΘL retL (by omega) (by omega)]
        exact ⟨_, Defeq.forallEDF hDf_left hBf_sort hBf_sort⟩
      -- (2) `prop = true → ∃ uD, D_f : .sort uD`
      · intro _; exact ⟨u_f, hDf_eq.left⟩
      -- (3) Used vs Unused step
      · intro hPropD
        by_cases hused : SrcFieldUsed dec sSort c f
        · left
          -- Obtain `GenericProjOK` for field `f`!
          have hGP_f : ∃ v_f, Metalean.Checker.Value.GenericProjOK L.E η (Head.here.map L.pre.sigs)
              sSort c hi lsFun v_f (splitFields (perm.toMeta ⟨f, hlt⟩)) := by
            cases hp : prop with
            | true =>
              have hDf0 : L.E[Γ] ⊢ D_f : .sort .zero := hPropD hp
              have hu0 : u_f = .zero := TypeEq.sort_inj L.hE hΓ (Defeq.uniqTy L.hE hΓ hDf_eq.left hDf0)
              subst hu0
              have hRec0 : (L.E.get η).block.RecAllowed lsFun .zero :=
                Or.inr fun ν => Nat.zero_le _
              cases hsf : splitFields (perm.toMeta ⟨f, hlt⟩) with
              | inl fd =>
                rw [hsf] at hmotive_f hearl_f
                exact ⟨.zero, Metalean.Checker.Value.GenericProjOK.mk_of_earlier L.hE hU hc_uniq hRec0 hmotive_f hearl_f⟩
              | inr rd =>
                rw [hsf] at hmotive_f hearl_f
                exact ⟨.zero, Metalean.Checker.Value.GenericProjOK.mk_of_earlier L.hE hU hc_uniq hRec0 hmotive_f hearl_f⟩
            | false =>
              have hio : gr = .io := by rcases hprop_or_io with h | h <;> [rw [hp] at h; exact h]; cases h
              obtain ⟨_, _, _, hPT_i⟩ := hIO_data hio
              exact hPT_i f (by omega) hlt hused
          obtain ⟨v_f, hGP_f⟩ := hGP_f
          let p_f := Metalean.Checker.Value.canonicalProjTerm L.E η (Head.here.map L.pre.sigs)
            sSort c hi lsFun v_f ps_raw (splitFields (perm.toMeta ⟨f, hlt⟩)) s'
          have hp_f_rep : CHeadRep W L Γ ρ (.proj n f s) p_f :=
            CHeadRep.proj hresI hcoI hdec hc_uniq hlt rfl hsRep hs_ind (fun _ => trivial) hGP_f
              (hState_pt (Nat.le_of_lt hlt) hSt)
          have hp_f_motive : L.E[Γ] ⊢ p_f :
              (Metalean.Checker.Value.canonicalProjMotive L.E η (Head.here.map L.pre.sigs)
                sSort c hi lsFun ps_raw (splitFields (perm.toMeta ⟨f, hlt⟩))).inst s' :=
            hGP_f.hasType L.hE hps_raw hs_ind
          have hp_f_D : L.E[Γ] ⊢ p_f : D_f := Defeq.defeqDF hDf_eq.symm hp_f_motive
          refine ⟨p_f, hp_f_rep, hp_f_D, fun fv' hpfv => ?_⟩
          have hBsub : B_f.subst (Subst.id.extend fv') =
              (tailPi ΘL retL (ι.nparams + f + 1) (by omega) (by omega)).subst (sub.extend fv') := by
            dsimp only [B_f]; rw [Expr.subst_subst, subst_comp_lift_extend]
          rw [hBsub]
          have hSt' : State (f + 1) (by omega) (sub.extend fv') := by
            refine ⟨fun p => ?_, fun j hjf hja hju => ?_⟩
            · have hcs : (⟨p.val, by have := p.isLt; omega⟩ : Var (ι.nparams + f + 1)) =
                  Fin.castSucc ⟨p.val, by have := p.isLt; omega⟩ := Fin.ext rfl
              exact (congrArg (sub.extend fv') hcs).trans
                (by rw [Subst.extend_castSucc]; exact hSt.1 p)
            · by_cases hjlt : j < f
              · have hval : (sub.extend fv') ⟨ι.nparams + j, by omega⟩ =
                    sub ⟨ι.nparams + j, by omega⟩ := by
                  have hcs : (⟨ι.nparams + j, by omega⟩ : Var (ι.nparams + f + 1)) =
                      Fin.castSucc ⟨ι.nparams + j, by omega⟩ := Fin.ext rfl
                  rw [hcs, Subst.extend_castSucc]
                rw [hval]
                exact hSt.2 j hjlt hja hju
              · rcases (show j = f by omega) with rfl
                have hlast : (⟨ι.nparams + j, by omega⟩ : Var (ι.nparams + j + 1)) =
                    Fin.last (ι.nparams + j) := Fin.ext rfl
                rw [hlast, Subst.extend_last]
                exact ⟨v_f, hGP_f, (Defeq.defeqDF hDf_eq hpfv).symm⟩
          have hmEq' : arity - 1 - f = arity - (f + 1) := by omega
          rw [hmEq']
          exact ihR (f + 1) (by omega) (by omega) (by omega) (sub.extend fv') hSt'
        · right
          obtain ⟨hTailM, hAllAv⟩ := hUnusedAvoid hlt hused
          exact ⟨hAllAv, hUnusedStep hused hTailM⟩
      -- (4) Avoided witness `∃ b, PiBodyAt ... b ∧ NodesAvoids b 0`
      · rintro ⟨b, hpb, hav⟩
        have hnotUsed : ¬ SrcFieldUsed dec sSort c f := fun hu => by
          obtain ⟨b', hpb', hnav⟩ := Layered.Session.rawUses_nodesV_iff.mp ((hRawUsesF f hlt).mpr hu)
          rw [piBodyAt_unique hpb' hpb] at hnav
          exact hnav hav
        obtain ⟨hTailM, _⟩ := hUnusedAvoid hlt hnotUsed
        exact hUnusedStep hnotUsed hTailM
    · -- `f = arity`, `arity - f = 0`, `rem = rem' + 1`: `T_f = .ind ...` cannot equal `.forallE`!
      rcases (show f = arity by omega) with rfl
      rw [Nat.sub_self, tailPi_end, hretL_gen sub ps_raw hSt.1]
      intro D B u hPi
      exact TypeEq_ind_ne_forallE L.hE hΓ ((TypeEq.ofDefEq hIndApp0).symm.trans (.ofDefEq hPi))

private theorem sound_projType_prop {W : World} {g : GenContextC} {Δ : Ctx}
    {gr : Grade} {s st : CVal} {n : Std.U32} {i : Nat} {τ : CVal}
    {ls : List Lvl} {cs : nbe.Class} {sargs : List CVal}
    {params : Std.Usize} {prop : Bool} {T0 T1 T2 P : CVal}
    {L : LogicalWorld} {dep m : Nat}
    {Γ : Metalean.Ctx L.ζ L.ps.length 0 m} {ρ : VarMap L.ζ L.ps.length m}
    {s' : Expr L.ζ L.ps.length m}
    {occI occC : Occurrence} {lvList : List (Level L.ps.length)}
    {ι : IndSig} {η : Head L.ζ (.inductive ι)} {sSort : Fin ι.nsorts}
    {dec : IndBlockDecor L.E η} {c : Fin (ι.nctors sSort)}
    {hi : IsEmpty (Fin (ι.nindices sSort))}
    {lsFun : Fin ι.nlevels → Level L.ps.length}
    {sargs' : List (Expr L.ζ L.ps.length m)}
    {ps_raw : Fin ι.nparams → Expr L.ζ L.ps.length m}
    {ctor : Std.U32} {cd : DeclInfo} {hndC : cd.params.Nodup}
    {ty₀ : Expr L.ζ cd.params.length 0}
    {T1' : Expr L.ζ L.ps.length m} {uSt : Level L.ps.length}
    (hL : WorldAgreesC W g (Form.inputNames W Δ (.projType gr s st n i τ)) L)
    (hLpp : WorldAgreesC W g (Form.inputNames W Δ (.projProp gr (.neutral (.const n ls cs) sargs) prop)) L)
    (hLpf : WorldAgreesC W g (Form.inputNames W Δ (.projFields s n prop 0 i T1 T2)) L)
    (hLw2 : WorldAgreesC W g (Form.inputNames W Δ (.whnf T2 P)) L)
    (hLdom : WorldAgreesC W g (Form.inputNames W Δ (.dom P τ)) L)
    (hLguard : WorldAgreesC W g (Form.inputNames W Δ (.propGuard prop τ)) L)
    (hΓ : L.E[Γ] ⊢ ok) (hρ : RigidDomBelow ρ.rigid dep)
    (hloc : LocalsPartialOK W L Γ ρ Δ.locals)
    (hsB : s.Below dep) (hneuB : (CVal.neutral (.const n ls cs) sargs).Below dep)
    (hT1B : T1.Below dep)
    (hsRep : RepC W L Γ ρ s s')
    (hs_ind : L.E[Γ] ⊢ s' : .ind η sSort lsFun ps_raw hi.elim)
    (hneuSort : L.E[Γ] ⊢ applyArgs (Metalean.Checker.Value.indHeadSpec L.E η sSort lsFun).term.wkClosed sargs' : .sort uSt)
    (hneuBeta : L.E[Γ] ⊢ applyArgs (Metalean.Checker.Value.indHeadSpec L.E η sSort lsFun).term.wkClosed sargs' ≡
      .ind η sSort lsFun ps_raw hi.elim : .sort uSt)
    (hps_raw : ∀ p, L.E[Γ] ⊢ ps_raw p : (L.E.get η).block.paramType lsFun ps_raw p)
    (hps_wf : L.E[Γ] ⊢ ps_raw ⊣ (L.E.get η).block.params{lsFun})
    (hresI : L.B.resolve n = some occI)
    (hcoI : L.B.coord occI = some (.ind η sSort))
    (hdec : L.B.indDecor η = some dec)
    (hlsI : List.Forall₂ (LvlDenotes L.ps) ls lvList)
    (hlsFun : Leap.EndStatement.listToFinFun lvList ι.nlevels = some lsFun)
    (hlenSargs : sargs.length = sargs'.length)
    (hsargsRep : ∀ j (hj : j < sargs.length), RepC W L Γ ρ (sargs[j]'hj) (sargs'[j]'(hlenSargs ▸ hj)))
    (hnpEq : params.val = ι.nparams)
    (hidxLen2 : sargs.length = params.val)
    (htakeEq : sargs.take params.val = sargs)
    (hsargsRepTake : List.Forall₂ (RepC W L Γ ρ) (sargs.take params.val) sargs')
    (hps_raw_eq : ps_raw = fun p : Fin ι.nparams => sargs'[p.val]'(by omega))
    (hsargsTyF : ∀ j (hj : j < sargs'.length), ∃ U, L.E[Γ] ⊢ sargs'[j]'hj : U)
    (hc_uniq : ∀ c' : Fin (ι.nctors sSort), c' = c)
    (hresC : L.B.resolve ctor = some occC)
    (hcoC' : L.B.coord occC = some (.ctor η sSort c))
    (hdeclC : W.decl ctor = some cd)
    (htyDen : ExprDenotes L.E .all L.B L.nodes L.srcLevels cd.params hndC .nil (fun _ => none) cd.ty ty₀)
    (htyPT : ExprProjTeleOK L.E L.B L.nodes cd.ty ty₀)
    (hlvLenC : lvList.length = cd.params.length)
    (hctorInfo : ∀ ind np nf, cd.kind = .Constructor ind np nf →
      ∃ (ι₂ : IndSig) (η₂ : Head L.ζ (.inductive ι₂)) (sSort₂ : Fin ι₂.nsorts)
        (c₂ : Fin (ι₂.nctors sSort₂)) (occI₂ : Occurrence),
        RoleCoord.ctor η sSort c = .ctor η₂ sSort₂ c₂ ∧
        L.B.resolve ind = some occI₂ ∧ L.B.coord occI₂ = some (.ind η₂ sSort₂) ∧
        np.val = ι₂.nparams ∧ nf.val = ι₂.allCtorArity (.inl sSort₂) c₂ ∧
        ((L.E.get η₂).block.level = .zero →
          (∀ c' : Fin (ι₂.nctors sSort₂), c' = c₂) →
          ∀ (hi₂ : IsEmpty (Fin (ι₂.nindices sSort₂))) (dec₂ : IndBlockDecor L.E η₂),
          L.B.indDecor η₂ = some dec₂ →
          ∃ (hEq : ι₂.nlevels = cd.params.length),
            Leap.SessionTheory.WrittenCtorTele Layered.Session.index L.E η₂ (Layered.Session.tableT L.B)
              (Layered.Session.nodesV L.nodes) cd.ty sSort₂ c₂ hi₂ dec₂ (hEq ▸ ty₀)))
    (hT1Rep : RepC W L Γ ρ T1 T1')
    (hT1_eq : L.E[Γ] ⊢ T1' ≡
      (((dec.srcFields (.inl sSort) c){lsFun}).pi
        (Metalean.Checker.Value.ctorHeadSpec L.E η sSort c lsFun (dec.ctorPerm (.inl sSort) c)
          ((dec.srcFields (.inl sSort) c){lsFun})).ret).subst ps_raw typ)
    (hlv0 : (L.E.get η).block.level = .zero)
    (ihPP : SoundnessMotive W g Δ (.projProp gr (.neutral (.const n ls cs) sargs) prop))
    (hdCT : Derives W Δ (.constType ctor ls T0))
    (hdIM : Derives W Δ (.instMany T0 (sargs.take params.val) T1))
    (hdPF : Derives W Δ (.projFields s n prop 0 i T1 T2))
    (ihPF : SoundnessMotive W g Δ (.projFields s n prop 0 i T1 T2))
    (hdWhnf2 : Derives W Δ (.whnf T2 P))
    (ihWhnf2 : SoundnessMotive W g Δ (.whnf T2 P))
    (hIsPi : IsPi P)
    (ihDom : SoundnessMotive W g Δ (.dom P τ))
    (ihGuard : SoundnessMotive W g Δ (.propGuard prop τ))
    (hIO_proj : gr = .io → ∃ p' U, CHeadRep W L Γ ρ (.proj n i s) p' ∧ L.E[Γ] ⊢ p' : U) :
    τ.Below dep ∧
    ∃ (p' τ' : Expr L.ζ L.ps.length m),
      CHeadRep W L Γ ρ (.proj n i s) p' ∧
      RepC W L Γ ρ τ τ' ∧
      L.E[Γ] ⊢ p' : τ' := by
  let arity := ι.allCtorArity (.inl sSort) c
  let perm := dec.ctorPerm (.inl sSort) c
  let srcF := (dec.srcFields (.inl sSort) c){lsFun}
  let HC := Metalean.Checker.Value.ctorHeadSpec L.E η sSort c lsFun perm srcF
  let HI := Metalean.Checker.Value.indHeadSpec L.E η sSort lsFun
  have hU : (L.E.get (Head.here.map L.pre.sigs)).block = Metalean.Checker.Value.PUnit.block := L.punitBlock
  have hprop_or_io : prop = true ∨ gr = .io := by
    cases gr with
    | io => exact Or.inr rfl
    | full =>
      cases hp : prop with
      | true => exact Or.inl rfl
      | false =>
        exfalso
        have hnotProp := ihPP rfl L hLpp dep Γ ρ (applyArgs HI.term.wkClosed sargs')
          hΓ hρ hloc hneuB (.neutral (.const hresI hcoI hlsI (by simp [denoteCoord, hlsFun, HI]))
            hlenSargs hsargsRep) ⟨uSt, hneuSort⟩ hp
        have hindZero : L.E[Γ] ⊢ .ind η sSort lsFun ps_raw hi.elim : .sort .zero := by
          have h := Defeq.indDF (E := L.E) (Γ := Γ) (η := η) (s := sSort) (ls := lsFun)
            (is₁ := hi.elim) (is₂ := hi.elim) hps_raw hi.elim
          simpa [hlv0] using h
        have hu0 : uSt = .zero := TypeEq.sort_inj L.hE hΓ
          (Defeq.uniqTy L.hE hΓ hneuBeta.right hindZero)
        exact hnotProp (hu0 ▸ hneuSort)
  -- Extract `gr = .io` witness if needed
  have hIO_data : gr = .io →
      ∃ (hlt : i < arity) (v_i : Level L.ps.length),
        Metalean.Checker.Value.GenericProjOK L.E η (Head.here.map L.pre.sigs) sSort c hi lsFun v_i
          (splitFields (perm.toMeta ⟨i, hlt⟩)) ∧
        PropProjTelescopeOK L.E (pre := L.pre) η sSort c hi lsFun dec i := by
    intro hio
    obtain ⟨p₀', U₀, hp₀Rep, _⟩ := hIO_proj hio
    cases hp₀Rep with
    | @proj ι₀ η₀ _ _ _ s₀' occ₀ sSort₀ c₀ hi₀ ls₀ v₀ ps₀ _ dec₀ hres₀ hco₀ hdec₀ _ hlt₀ hfi₀ hs₀Rep hs₀Ind _ hGP₀ hPT₀ =>
      rw [hresI] at hres₀; cases hres₀
      rw [hcoI] at hco₀; cases hco₀
      rw [hdec] at hdec₀; cases hdec₀
      have hc0Eq : c₀ = c := hc_uniq c₀
      subst hc0Eq
      rcases Subsingleton.elim hi hi₀ with rfl
      subst hfi₀
      have hsEq := repC_unique_defeq hL hΓ hsRep hs₀Rep hs_ind hs₀Ind
      have hindEq : L.E[Γ] ⊢ .ind η sSort lsFun ps_raw hi.elim ≡ .ind η sSort ls₀ ps₀ hi.elim typ :=
        Defeq.uniqTy L.hE hΓ hsEq.right hs₀Ind
      have hindZero : L.E[Γ] ⊢ .ind η sSort lsFun ps_raw hi.elim : .sort .zero := by
        have h := Defeq.indDF (E := L.E) (Γ := Γ) (η := η) (s := sSort) (ls := lsFun)
          (is₁ := hi.elim) (is₂ := hi.elim) hps_raw hi.elim
        simpa [hlv0] using h
      have hindDefeq := typeEq_defeq_at_pt L.hE hΓ hindEq hindZero
      have hlsEq : ls₀ = lsFun := (Defeq.ind_model_inv L.hE hΓ hindDefeq).1.symm
      subst hlsEq
      exact ⟨hlt₀, v₀, hGP₀, hPT₀⟩
  obtain ⟨cind, cnp, cnf, hcdKind⟩ := hL.ctorCoordKind ctor cd occC η sSort c hdeclC hresC hcoC'
  obtain ⟨ι₂, η₂, sSort₂, c₂, occI₂, hrcC2, _, _, _, _, hPropInfo⟩ :=
    hctorInfo cind cnp cnf hcdKind
  cases hrcC2
  obtain ⟨hLvEq, hwct⟩ := hPropInfo hlv0 hc_uniq hi dec hdec
  obtain ⟨Pw, ret₀, hty₀Eq, -, -, -, -, ⟨hdI, hhdI, hret₀⟩, hRawUses, hSupp⟩ := hwct
  have hRawUsesF : ∀ (f : Nat) (_ : f < arity),
      Leap.SessionTheory.RawUses Layered.Session.index (Layered.Session.nodesV L.nodes) cd.ty ι.nparams f ↔
        SrcFieldUsed dec sSort c f := hRawUses
  let Θ₀ : Metalean.Ctx L.ζ ι.nlevels 0 (ι.nparams + arity) := Pw ++ dec.srcFields (.inl sSort) c
  -- Subcase `arity = 0`: `T1' ≡ .ind ...`, contradicts `IsPi P`!
  by_cases harity0 : arity = 0
  · let Post0 : Expr L.ζ L.ps.length m → Prop := fun A =>
      (∃ uA, L.E[Γ] ⊢ A : .sort uA) ∧ ∀ D B u, ¬ (L.E[Γ] ⊢ A ≡ .forallE D B : .sort u)
    have hPost0Congr : ∀ A B u, (L.E[Γ] ⊢ A ≡ B : .sort u) → Post0 A → Post0 B := by
      intro A B u hAB ⟨_, hNoPi⟩
      refine ⟨⟨u, hAB.right⟩, fun D B' u' hBpi => ?_⟩
      have huEq : u = u' := TypeEq.sort_inj L.hE hΓ (Defeq.uniqTy L.hE hΓ hAB.right hBpi.left)
      exact hNoPi D B' u' ((huEq ▸ hAB).trans hBpi)
    have hHCarity0 : HC.arity = ι.nparams := by change ι.nparams + arity = ι.nparams; omega
    have hsrcNil : srcF.pi HC.ret = hHCarity0 ▸ HC.ret :=
      ctx_pi_nil_eq_pt hHCarity0 srcF HC.ret
    have hT1_ind : L.E[Γ] ⊢ T1' ≡ .ind η sSort lsFun ps_raw hi.elim typ := by
      have hsubRet : (hHCarity0 ▸ HC.ret : Expr L.ζ L.ps.length ι.nparams).subst ps_raw =
          Expr.ind η sSort lsFun ps_raw hi.elim := by
        have hcastSub : ∀ {x : Nat} (hx : x = ι.nparams) (e : Expr L.ζ L.ps.length x),
            (hx ▸ e : Expr L.ζ L.ps.length ι.nparams).subst ps_raw =
            e.subst (fun v => ps_raw ⟨v.val, hx ▸ v.isLt⟩) := by rintro _ rfl _; rfl
        rw [hcastSub]
        simp only [HC, Metalean.Checker.Value.ctorHeadSpec, Expr.subst_ind, Expr.subst_var]
        congr 1; funext j; exact hi.elim j
      rwa [hsrcNil, hsubRet] at hT1_eq
    have hPostT1 : Post0 T1' := by
      refine ⟨hT1_ind.left, fun D B u hPi => ?_⟩
      exact TypeEq_ind_ne_forallE L.hE hΓ (hT1_ind.symm.trans (.ofDefEq hPi))
    have hPerm0 : ProjFieldsPerm W L Γ ρ s n prop Post0 (some (cd.ty, ι.nparams, 0)) 0 i T1' := by
      refine ⟨Nat.zero_le i, ?_⟩
      cases i with
      | zero => exact hPostT1
      | succ _ => exact hPostT1.2
    obtain ⟨hT2B, T2', hT2Rep, ⟨⟨uT2, hT2Sort⟩, hNoPi⟩⟩ :=
      ihPF.2 L hLpf dep Γ ρ T1' Post0 (some (cd.ty, ι.nparams, 0)) hΓ hρ hloc hsB hT1B
        ⟨s', _, hsRep, hs_ind⟩ hPost0Congr
        (fun _ _ _ h => by cases h; trivial) hT1Rep (fun _ => hT1_ind.left) hPerm0
    obtain ⟨_, P', hPRep, hT2P⟩ :=
      ihWhnf2.2 L hLw2 dep Γ ρ T2' hΓ hρ hloc hT2B hT2Rep ⟨.sort uT2, hT2Sort⟩
    obtain ⟨D_P, B_P, rfl⟩ : ∃ D_P B_P, P' = .forallE D_P B_P := by
      cases P with
      | pi _ _ _ | lamType _ _ _ => cases hPRep; exact ⟨_, _, rfl⟩
      | sort _ | nat _ | str _ | neutral _ _ | lam _ _ _ | unused => cases hIsPi
    exact absurd (hT2P (.sort uT2) hT2Sort) (hNoPi D_P B_P uT2)
  · -- Subcase `0 < arity`: use `derives_constType_instMany_pi`!
    have harityPos : 0 < arity := by omega
    have hlsLenI : lvList.length = ι.nlevels := by
      simp only [Leap.EndStatement.listToFinFun] at hlsFun
      split at hlsFun <;> [assumption; cases hlsFun]
    have hlsFunGet : ∀ j : Fin ι.nlevels, lsFun j = lvList[j.val]'(by have := j.isLt; omega) := by
      intro j
      simp only [Leap.EndStatement.listToFinFun, hlsLenI, ↓reduceDIte, Option.some.injEq] at hlsFun
      subst hlsFun; rfl
    -- Transport `htyDen`, `htyPT`, `Θ₀`, `ret₀` across `hLvEq : ι.nlevels = cd.params.length`
    let Θc : Metalean.Ctx L.ζ cd.params.length 0 (ι.nparams + arity) := hLvEq ▸ Θ₀
    let retc : Expr L.ζ cd.params.length (ι.nparams + arity) := hLvEq ▸ ret₀
    have hback : ∀ (n : Nat) (h' : ι.nlevels = n) (e : Expr L.ζ n 0) (x : Expr L.ζ ι.nlevels 0),
        (h' ▸ e : Expr L.ζ ι.nlevels 0) = x → e = (h' ▸ x : Expr L.ζ n 0) := by
      rintro _ rfl e x he; exact he
    have htyEqC : ty₀ = Θc.pi retc := (hback _ hLvEq ty₀ _ hty₀Eq).trans (cast_ctx_pi_pt hLvEq Θ₀ ret₀)
    have hdenC' : ExprDenotes L.E .all L.B L.nodes L.srcLevels cd.params hndC .nil (fun _ => none) cd.ty (Θc.pi retc) :=
      htyEqC ▸ htyDen
    have hptC' : ExprProjTeleOK L.E L.B L.nodes cd.ty (Θc.pi retc) :=
      htyEqC ▸ htyPT
    have ⟨hVP1, hT1RepRaw⟩ :=
      derives_constType_instMany_pi hL hdeclC hlsI hdenC' hptC' hdCT hdIM
        (by rw [htakeEq, hidxLen2, hnpEq]) hsargsRepTake hsargsTyF harityPos hlvLenC
    -- Identify `(Θc{lsFunC})` and `(retc{lsFunC})` with `Θ₀{lsFun}` and `ret₀{lsFun}`!
    let lsFunC : Param cd.params.length → Level L.ps.length := fun j => lvList[j.val]'(by omega)
    have hΘEq : Θc{lsFunC} = Θ₀{lsFun} :=
      cast_ctx_instL_pt hLvEq Θ₀ lsFun lsFunC (fun j => hlsFunGet j)
    have hretEq : retc{lsFunC} = ret₀{lsFun} :=
      cast_expr_instL_pt hLvEq ret₀ lsFun lsFunC (fun j => hlsFunGet j)
    let ΘL : Metalean.Ctx L.ζ L.ps.length 0 (ι.nparams + arity) := Θ₀{lsFun}
    let retL : Expr L.ζ L.ps.length (ι.nparams + arity) := ret₀{lsFun}
    have hT1RepExact : RepC W L Γ ρ T1
        ((tailPi ΘL retL ι.nparams (Nat.zero_le _) (by omega)).subst ps_raw) := by
      have h1 : (tailPi (Θc{lsFunC}) (retc{lsFunC}) ι.nparams (Nat.zero_le _) (by omega)).subst
            (fun v : Fin ι.nparams => sargs'[v.val]'(by omega)) =
          (tailPi ΘL retL ι.nparams (Nat.zero_le _) (by omega)).subst ps_raw := by
        rw [hΘEq, hretEq, hps_raw_eq]
      rwa [h1] at hT1RepRaw
    -- Helper: `ΘL = params{lsFun} ++ srcF`
    have hΘL_eq : ΘL = Pw{lsFun} ++ srcF := by
      change Ctx.instL lsFun (Pw ++ dec.srcFields (.inl sSort) c) = _
      exact Ctx.instL_append lsFun _ _
    -- Partial substitution invariant `State f sub`:
    let State := fun (f : Nat) (_ : f ≤ arity) => FieldPrefix Γ s' dec c hi lsFun ps_raw f
    -- Helper: from `State f sub`, get `PropProjTelescopeOK ... f` AND `hearlier` for field `f`!
    have hState_pt : ∀ {f} (hf : f ≤ arity) {sub}, State f hf sub →
        PropProjTelescopeOK L.E (pre := L.pre) η sSort c hi lsFun dec f := by
      intro f hf sub hSt j hjf hjt hused
      obtain ⟨v_j, hGP_j, _⟩ := hSt.2 j hjf hjt hused
      exact ⟨v_j, hGP_j⟩
    -- Key Lemma: for any `f < arity` and `State f sub`, `propProjMotiveOK` types `canonicalProjMotive`
    -- AND `(ΘL.entry (a + f)).subst sub ≡ (canonicalProjMotive ...).inst s' : .sort u_f`!
    have hState_dom := @fieldPrefix_domain W g _ L m Γ s' ι η sSort dec c hi lsFun ps_raw cd Pw ΘL
      hL hΓ hs_ind hps_raw hps_wf hdec hc_uniq hlv0 hΘL_eq hRawUsesF hSupp
    -- The written terminal is the former's head term applied to the parameter variables.
    have hdI_eq : hdI = (Metalean.Checker.Value.indHeadSpec L.E η sSort Level.param).term := by
      simp only [Leap.SessionTheory.denoteCoord, Option.map_eq_some_iff] at hhdI
      obtain ⟨ls0, hls0, rfl⟩ := hhdI
      have hls : ls0 = Level.param := by
        unfold Leap.EndStatement.listToFinFun at hls0
        simp only [List.length_map, List.length_finRange, ↓reduceDIte, Option.some.injEq] at hls0
        subst hls0
        funext j
        simp
      rw [hls]
    have hHI_inst : hdI{lsFun} = HI.term := by
      rw [hdI_eq]
      simp [Metalean.Checker.Value.indHeadSpec, Metalean.Checker.Value.HeadSpec.term, HI]
    have hretL_gen : ∀ {m' : Nat} (σ : Subst L.ζ L.ps.length (ι.nparams + arity) m')
        (ps' : Fin ι.nparams → Expr L.ζ L.ps.length m'),
        (∀ p : Fin ι.nparams, σ ⟨p.val, by have := p.isLt; omega⟩ = ps' p) →
        retL.subst σ = HI.term.wkClosed.apps ps' := by
      intro m' σ ps' hσ
      simp only [retL, hret₀, Expr.instL_apps, Expr.instL_wkClosed, hHI_inst, Expr.subst_apps,
        Expr.wkClosed_subst]
      congr 1
      funext q
      simp only [InstLevel.inst_apply, Expr.inst_var, Expr.subst_var]
      exact hσ q
    have hretL_eq : retL = HI.term.wkClosed.apps
        (fun q : Fin ι.nparams => (.var ⟨q.val, by have := q.isLt; omega⟩ : Expr L.ζ L.ps.length (ι.nparams + arity))) := by
      have h := hretL_gen Subst.id (fun q => .var ⟨q.val, by have := q.isLt; omega⟩) (fun _ => rfl)
      rwa [Expr.subst_id] at h
    have hindZero₀ : L.E[Γ] ⊢ Expr.ind η sSort lsFun ps_raw hi.elim : .sort .zero := by
      have h := Defeq.indDF (E := L.E) (Γ := Γ) (η := η) (s := sSort) (ls := lsFun)
        (is₁ := hi.elim) (is₂ := hi.elim) hps_raw hi.elim
      simpa [hlv0] using h
    have hIndApp0 : L.E[Γ] ⊢ HI.term.wkClosed.apps ps_raw ≡ .ind η sSort lsFun ps_raw hi.elim : .sort .zero := by
      have hlenS : sargs'.length = ι.nparams := by omega
      have happ : applyArgs HI.term.wkClosed sargs' = HI.term.wkClosed.apps ps_raw := by
        rw [applyArgs_eq_apps HI.term.wkClosed sargs' hlenS, hps_raw_eq]
      have hu0 : uSt = .zero := TypeEq.sort_inj L.hE hΓ (Defeq.uniqTy L.hE hΓ hneuBeta.right hindZero₀)
      rw [← happ, ← hu0]
      exact hneuBeta
    -- Helper: `¬ SrcFieldUsed dec sSort c f` implies `NodesAvoids L.nodes b 0` for `PiBodyAt L.nodes cd.ty (a + f) b`
    -- AND `(tailPi ΘL retL (a + f + 1)).mentions (Fin.last (a + f)) = false`!
    have hUnusedAvoid : ∀ {f} (hf : f < arity), ¬ SrcFieldUsed dec sSort c f →
        ((tailPi ΘL retL (ι.nparams + f + 1) (by omega) (by omega)).mentions
          (Fin.last (ι.nparams + f)) = false) ∧
        (∀ b, PiBodyAt L.nodes cd.ty (ι.nparams + f) b → NodesAvoids L.nodes b 0) := by
      intro f hf hnotUsed
      have hTailM : (tailPi ΘL retL (ι.nparams + f + 1) (by omega) (by omega)).mentions
          (Fin.last (ι.nparams + f)) = false := by
        apply tailPi_mentions_false ΘL retL (by omega) (by omega) (Fin.last (ι.nparams + f))
        · intro k hpk hkb
          have hEnt : ΘL.entry (p := k) (by omega) hkb =
              ((dec.srcFields (.inl sSort) c).entry (p := k) (by omega) hkb){lsFun} := by
            rw [hΘL_eq, Ctx.entry_append_right _ _ (by omega) (by omega) hkb]
            exact (Ctx.entry_instL lsFun _ (by omega) hkb).symm
          rw [hEnt, Expr.mentions_instL]
          have hvar : (⟨(Fin.last (ι.nparams + f)).val, by omega⟩ : Var k) = ⟨ι.nparams + f, by omega⟩ := Fin.ext rfl
          rw [hvar]
          cases hm : ((dec.srcFields (.inl sSort) c).entry (p := k) (by omega) hkb).mentions
              ⟨ι.nparams + f, by omega⟩ with
          | false => rfl
          | true =>
            exfalso; apply hnotUsed
            refine ⟨k - ι.nparams, by omega, by omega, ?_⟩
            have hcastM : ∀ {p₁ p₂ : Nat} (heq : p₁ = p₂) (h1 : ι.nparams ≤ p₁) (h2 : p₁ < ι.nparams + arity)
                (h3 : ι.nparams + f < p₁),
                ((dec.srcFields (.inl sSort) c).entry (p := p₁) h1 h2).mentions ⟨ι.nparams + f, h3⟩ =
                ((dec.srcFields (.inl sSort) c).entry (p := p₂) (heq ▸ h1) (heq ▸ h2)).mentions
                  ⟨ι.nparams + f, heq ▸ h3⟩ := by rintro _ _ rfl _ _ _; rfl
            rw [hcastM (show ι.nparams + (k - ι.nparams) = k by omega) (by omega) (by omega) (by omega)]
            exact hm
        · rw [hretL_eq]
          refine apps_mentions_false_pt _ _ _ (wkClosed_mentions_false_pt _ _) fun q => ?_
          simp only [Expr.mentions, beq_eq_false_iff_ne, ne_eq, Fin.ext_iff, Fin.val_last]
          have := q.isLt; omega
      refine ⟨hTailM, fun b hpb => ?_⟩
      have hTailMc : (tailPi Θc retc (ι.nparams + f + 1) (Nat.zero_le _) (by omega)).mentions
          (Fin.last (ι.nparams + f)) = false := by
        have h1 := congrArg (fun e => e.mentions (Fin.last (ι.nparams + f)))
          (tailPi_instL lsFunC Θc retc (Nat.zero_le (ι.nparams + f + 1)) (by omega))
        rw [Expr.mentions_instL, hΘEq, hretEq] at h1
        exact h1.trans hTailM
      exact tailPi_body_avoids hdenC' (by omega) hTailMc b hpb
    have hBuildPerm := projFields_perm_aux (i := i) (retL := retL) (Pw := Pw) (ΘL := ΘL)
      (cd := cd) hsRep hresI hcoI hL hΓ hs_ind hps_raw hps_wf hdec hc_uniq hlv0 hΘL_eq
      hRawUsesF hSupp hprop_or_io hIO_data hretL_gen hIndApp0 hUnusedAvoid
    have hSt0 : State 0 (Nat.zero_le arity) ps_raw :=
      ⟨fun p => rfl, fun _ hj _ _ => by omega⟩
    -- Now split on `i < arity` vs `arity ≤ i`!
    by_cases hiLt : i < arity
    · let PostLt : Expr L.ζ L.ps.length m → Prop := fun A =>
        ∀ D B, (A = .forallE D B ∨ ∃ u, L.E[Γ] ⊢ A ≡ .forallE D B : .sort u) →
          (∃ uD, L.E[Γ] ⊢ D : .sort uD) ∧
          ((prop = true → L.E[Γ] ⊢ D : .sort .zero) →
            ∃ p', CHeadRep W L Γ ρ (.proj n i s) p' ∧ L.E[Γ] ⊢ p' : D)
      have hPostCongr : ∀ A B u, (L.E[Γ] ⊢ A ≡ B : .sort u) → PostLt A → PostLt B := by
        intro A B u hAB hPA D B' hB
        rcases hB with rfl | ⟨u', hBpi⟩
        · exact hPA D B' (Or.inr ⟨u, hAB⟩)
        · have huEq : u = u' := TypeEq.sort_inj L.hE hΓ (Defeq.uniqTy L.hE hΓ hAB.right hBpi.left)
          exact hPA D B' (Or.inr ⟨u', (huEq ▸ hAB).trans hBpi⟩)
      have hPerm : ProjFieldsPerm W L Γ ρ s n prop PostLt (some (cd.ty, ι.nparams, arity)) 0 i
          ((tailPi ΘL retL ι.nparams (Nat.zero_le _) (by omega)).subst ps_raw) := by
        refine ⟨Nat.zero_le i, ?_⟩
        have h1 := hBuildPerm PostLt hPostCongr (fun hf sub hSt => by
          rw [tailPi_step ΘL retL (by omega) (by omega)]
          simp only [Expr.subst_forallE]
          obtain ⟨u_i, hmotive_i, _, hearl_i, hDi_eq⟩ := hState_dom hf hSt
          intro D B hD
          have hDi_D : L.E[Γ] ⊢ (ΘL.entry (p := ι.nparams + i) (by omega) (by omega)).subst sub ≡ D : .sort u_i := by
            rcases hD with hEq | ⟨u, hEq⟩
            · cases hEq; exact hDi_eq.left
            · have hte := (TypeEq.forallE_inj L.hE hΓ (.ofDefEq hEq)).1
              exact typeEq_defeq_at_pt L.hE hΓ hte hDi_eq.left
          refine ⟨⟨u_i, hDi_D.right⟩, fun hPropD => ?_⟩
          have hGP_i : ∃ v_i, Metalean.Checker.Value.GenericProjOK L.E η (Head.here.map L.pre.sigs)
              sSort c hi lsFun v_i (splitFields (perm.toMeta ⟨i, hf⟩)) := by
            cases hp : prop with
            | true =>
              have hD0 : L.E[Γ] ⊢ D : .sort .zero := hPropD hp
              have hu0 : u_i = .zero := TypeEq.sort_inj L.hE hΓ (Defeq.uniqTy L.hE hΓ hDi_D.right hD0)
              subst hu0
              have hRec0 : (L.E.get η).block.RecAllowed lsFun .zero :=
                Or.inr fun ν => Nat.zero_le _
              refine ⟨.zero, ?_⟩
              cases hsf : splitFields (perm.toMeta ⟨i, hf⟩) with
              | inl fd =>
                rw [hsf] at hmotive_i hearl_i
                exact Metalean.Checker.Value.GenericProjOK.mk_of_earlier L.hE hU hc_uniq hRec0 hmotive_i hearl_i
              | inr rd =>
                rw [hsf] at hmotive_i hearl_i
                exact Metalean.Checker.Value.GenericProjOK.mk_of_earlier L.hE hU hc_uniq hRec0 hmotive_i hearl_i
            | false =>
              have hio : gr = .io := by rcases hprop_or_io with h | h <;> [rw [hp] at h; exact h]; cases h
              obtain ⟨_, v_i, hGP_i, _⟩ := hIO_data hio
              exact ⟨v_i, hGP_i⟩
          obtain ⟨v_i, hGP_i⟩ := hGP_i
          let p_i := Metalean.Checker.Value.canonicalProjTerm L.E η (Head.here.map L.pre.sigs)
            sSort c hi lsFun v_i ps_raw (splitFields (perm.toMeta ⟨i, hf⟩)) s'
          refine ⟨p_i, CHeadRep.proj hresI hcoI hdec hc_uniq hf rfl hsRep hs_ind (fun _ => trivial) hGP_i
            (hState_pt (Nat.le_of_lt hf) hSt), ?_⟩
          exact Defeq.defeqDF (hDi_eq.symm.trans hDi_D) (hGP_i.hasType L.hE hps_raw hs_ind))
          (fun hf => by omega) i 0 (by omega) (Nat.zero_le i) (Nat.zero_le arity) ps_raw hSt0
        simpa [Nat.sub_zero] using h1
      obtain ⟨hT2B, T2', hT2Rep, hPostT2⟩ :=
        ihPF.2 L hLpf dep Γ ρ _ PostLt (some (cd.ty, ι.nparams, arity)) hΓ hρ hloc hsB hT1B
          ⟨s', _, hsRep, hs_ind⟩ hPostCongr
          (fun r₀ b₀ m₀ h => by cases h; simpa using hVP1)
          hT1RepExact
          (fun h => by
            rcases h with h | ⟨_, _, h⟩
            · cases h
            · injection h with h'; have h0 : arity = 0 := congrArg (·.2.2) h'; omega)
          hPerm
      obtain ⟨d₂, σ₂, b₂, rfl⟩ := derives_projFields_valHasPisAt hLpf hdPF (by simpa using hVP1) (by omega)
      have hPeq := derives_whnf_pi hdWhnf2
      subst hPeq
      obtain ⟨D₂, B₂, rfl⟩ : ∃ D₂ B₂, T2' = .forallE D₂ B₂ := by cases hT2Rep; exact ⟨_, _, rfl⟩
      obtain ⟨⟨uD, hD₂Sort⟩, hMkProj⟩ := hPostT2 D₂ B₂ (Or.inl rfl)
      obtain ⟨hτB, τ', hτRep, hD₂τ⟩ :=
        ihDom.2.1 L hLdom dep Γ ρ D₂ B₂ hΓ hρ hloc hT2B (Or.inl hT2Rep) ⟨uD, hD₂Sort⟩
      have hD₂τ' := hD₂τ uD hD₂Sort
      have hPropD₂ : prop = true → L.E[Γ] ⊢ D₂ : .sort .zero := by
        intro hp
        have hτ0 := ihGuard hp L hLguard dep Γ ρ τ' hΓ hρ hloc hτB hτRep ⟨uD, hD₂τ'.right⟩
        have hu0 : uD = .zero := TypeEq.sort_inj L.hE hΓ (Defeq.uniqTy L.hE hΓ hD₂τ'.right hτ0)
        exact hu0 ▸ hD₂Sort
      obtain ⟨p_i, hp_i_rep, hp_i_D⟩ := hMkProj hPropD₂
      exact ⟨hτB, p_i, τ', hp_i_rep, hτRep, Defeq.defeqDF hD₂τ' hp_i_D⟩
    · -- `arity ≤ i`: `PostGe` forbids `T2' ≡ .forallE`, contradicting `IsPi P`!
      let PostGe : Expr L.ζ L.ps.length m → Prop := fun A =>
        (∃ uA, L.E[Γ] ⊢ A : .sort uA) ∧ ∀ D B u, ¬ (L.E[Γ] ⊢ A ≡ .forallE D B : .sort u)
      have hPostCongr : ∀ A B u, (L.E[Γ] ⊢ A ≡ B : .sort u) → PostGe A → PostGe B := by
        intro A B u hAB ⟨_, hNoPi⟩
        refine ⟨⟨u, hAB.right⟩, fun D B' u' hBpi => ?_⟩
        have huEq : u = u' := TypeEq.sort_inj L.hE hΓ (Defeq.uniqTy L.hE hΓ hAB.right hBpi.left)
        exact hNoPi D B' u' ((huEq ▸ hAB).trans hBpi)
      have hPerm : ProjFieldsPerm W L Γ ρ s n prop PostGe (some (cd.ty, ι.nparams, arity)) 0 i
          ((tailPi ΘL retL ι.nparams (Nat.zero_le _) (by omega)).subst ps_raw) := by
        refine ⟨Nat.zero_le i, ?_⟩
        have h1 := hBuildPerm PostGe hPostCongr (fun hf => by omega) (fun _ => by
          have h := Defeq.indDF (E := L.E) (Γ := Γ) (η := η) (s := sSort) (ls := lsFun)
            (is₁ := hi.elim) (is₂ := hi.elim) hps_raw hi.elim
          exact ⟨⟨.zero, by simpa [hlv0] using h⟩, fun D B u hPi => TypeEq_ind_ne_forallE L.hE hΓ (.ofDefEq hPi)⟩)
          i 0 (by omega) (Nat.zero_le i) (Nat.zero_le arity) ps_raw hSt0
        simpa [Nat.sub_zero] using h1
      obtain ⟨hT2B, T2', hT2Rep, ⟨⟨uT2, hT2Sort⟩, hNoPi⟩⟩ :=
        ihPF.2 L hLpf dep Γ ρ _ PostGe (some (cd.ty, ι.nparams, arity)) hΓ hρ hloc hsB hT1B
          ⟨s', _, hsRep, hs_ind⟩ hPostCongr
          (fun r₀ b₀ m₀ h => by cases h; simpa using hVP1)
          hT1RepExact
          (fun h => by
            rcases h with h | ⟨_, _, h⟩
            · cases h
            · injection h with h'; have h0 : arity = 0 := congrArg (·.2.2) h'; omega)
          hPerm
      obtain ⟨_, P', hPRep, hT2P⟩ :=
        ihWhnf2.2 L hLw2 dep Γ ρ T2' hΓ hρ hloc hT2B hT2Rep ⟨.sort uT2, hT2Sort⟩
      obtain ⟨D_P, B_P, rfl⟩ : ∃ D_P B_P, P' = .forallE D_P B_P := by
        cases P with
        | pi _ _ _ | lamType _ _ _ => cases hPRep; exact ⟨_, _, rfl⟩
        | sort _ | nat _ | str _ | neutral _ _ | lam _ _ _ | unused => cases hIsPi
      exact absurd (hT2P (.sort uT2) hT2Sort) (hNoPi D_P B_P uT2)

private theorem canonicalProjections_wf
    {L : LogicalWorld} {m : Nat} {Γ : Metalean.Ctx L.ζ L.ps.length 0 m}
    {s' : Expr L.ζ L.ps.length m}
    {ι : IndSig} {η : Head L.ζ (.inductive ι)} {sSort : Fin ι.nsorts}
    {dec : IndBlockDecor L.E η} {c : Fin (ι.nctors sSort)}
    {hi : IsEmpty (Fin (ι.nindices sSort))}
    {lsFun : Fin ι.nlevels → Level L.ps.length}
    {ps_raw : Fin ι.nparams → Expr L.ζ L.ps.length m}
    (hs_ind : L.E[Γ] ⊢ s' : .ind η sSort lsFun ps_raw hi.elim)
    (hps_raw : ∀ p, L.E[Γ] ⊢ ps_raw p : (L.E.get η).block.paramType lsFun ps_raw p)
    (hΓpOk : L.E[(L.E.get η).block.params{lsFun}] ⊢ ok)
    (hEx : Leap.SessionTheory.RowFieldExchange L.E η dec (.inl sSort) c)
    (hGP_ord : ∀ (f : Fin (ι.ctors sSort c).nfields),
      Metalean.Checker.Value.GenericProjOK L.E η (Head.here.map L.pre.sigs) sSort c hi lsFun
        (((L.E.get η).block.ctors sSort c).ordinary f).level{lsFun} (.inl f))
    (hGP_rec : ∀ (r : Fin (ι.ctors sSort c).nrecFields),
      ∃ v_r : Level L.ps.length,
        Metalean.Checker.Value.GenericProjOK L.E η (Head.here.map L.pre.sigs) sSort c hi lsFun v_r (.inr r)) :
  let arity := ι.allCtorArity (.inl sSort) c
  let perm := dec.ctorPerm (.inl sSort) c
  let srcF := (dec.srcFields (.inl sSort) c){lsFun}
  ∀ (hGP_all : ∀ (j : Fin arity),
      ∃ v_j : Level L.ps.length,
        Metalean.Checker.Value.GenericProjOK L.E η (Head.here.map L.pre.sigs) sSort c hi lsFun v_j
          (splitFields (perm.toMeta j))),
  let projs_all : Fin arity → Expr L.ζ L.ps.length m := fun j =>
    Metalean.Checker.Value.canonicalProjTerm L.E η (Head.here.map L.pre.sigs) sSort c hi lsFun
      (hGP_all j).choose ps_raw (splitFields (perm.toMeta j)) s'
  L.E[Γ] ⊢ Fin.append ps_raw projs_all ⊣ ((L.E.get η).block.params{lsFun} ++ srcF) := by
    intro arity perm srcF hGP_all projs_all
    have hArity : arity = (ι.ctors sSort c).nfields + (ι.ctors sSort c).nrecFields := rfl
    let p_ord : Fin (ι.ctors sSort c).nfields → Expr L.ζ L.ps.length m := fun f =>
      Metalean.Checker.Value.canonicalProjTerm L.E η (Head.here.map L.pre.sigs) sSort c hi lsFun
        (((L.E.get η).block.ctors sSort c).ordinary f).level{lsFun} ps_raw (.inl f) s'
    let p_rec : Fin (ι.ctors sSort c).nrecFields → Expr L.ζ L.ps.length m := fun r =>
      Metalean.Checker.Value.canonicalProjTerm L.E η (Head.here.map L.pre.sigs) sSort c hi lsFun
        (hGP_rec r).choose ps_raw (.inr r) s'
    have hord_wf : L.E[Γ] ⊢ Fin.append ps_raw p_ord ⊣
        ((L.E.get η).block.params ++ ((L.E.get η).block.ctors sSort c).ordinaryTele){lsFun} := by
      refine Ctor.forall_ordinarySubst (le_refl _) hps_raw fun prior => ?_
      have ht := (hGP_ord prior).hasType L.hE hps_raw hs_ind
      have htyEq : (Metalean.Checker.Value.canonicalProjMotive L.E η (Head.here.map L.pre.sigs)
            sSort c hi lsFun ps_raw (.inl prior)).inst s' =
          ((((L.E.get η).block.ctors sSort c).ordinary prior).type{lsFun}).subst
            (Fin.append ps_raw fun prev : Fin prior.val => p_ord (prev.castLE prior.isLt.le)) := by
        unfold Metalean.Checker.Value.canonicalProjMotive Metalean.Checker.Value.canonicalOrdProjMotive
        rw [Expr.inst, Expr.subst_subst]
        apply Expr.subst_eq_of_agrees_on_mentions
        intro w hw
        rw [Expr.mentions_instL] at hw
        cases w using Fin.addCases with
        | left p => simp only [Subst.comp, Fin.append_left, Expr.wk_subst_extend, Expr.subst_id]
        | right j =>
          have hment : (((L.E.get η).block.ctors sSort c).ordinary prior).type.mentions
              ⟨ι.nparams + j.val, by omega⟩ = true := by simpa [Fin.natAdd] using hw
          simp only [Subst.comp, Fin.append_right, hment, ↓reduceIte]
          change (Metalean.Checker.Value.canonicalProjTerm L.E η (Head.here.map L.pre.sigs) sSort c hi lsFun
            (((L.E.get η).block.ctors sSort c).ordinary (j.castLE prior.isLt.le)).level{lsFun}
            (fun p => (ps_raw p).wk) (.inl (j.castLE prior.isLt.le)) (.var (Fin.last m))).subst (Subst.id.extend s') = _
          rw [Metalean.Checker.Value.canonicalProjTerm_subst]
          simp only [Expr.subst_var, Subst.extend_last]
          congr 1; funext p; exact Expr.inst_wk (ps_raw p) s'
      rwa [htyEq] at ht
    have hrec_ty : ∀ (r : Fin (ι.ctors sSort c).nrecFields),
        L.E[Γ] ⊢ p_rec r :
          (((L.E.get η).block.ctors sSort c).recursive r).instantiatedType (L.E.get η).block η lsFun ps_raw
            (Fin.append ps_raw p_ord) := by
      intro r
      have ht := (hGP_rec r).choose_spec.hasType L.hE hps_raw hs_ind
      rw [← Metalean.Checker.Value.recFieldBaseType_instL_subst L.E η sSort c r lsFun ps_raw p_ord]
      have htyEq : (Metalean.Checker.Value.canonicalProjMotive L.E η (Head.here.map L.pre.sigs)
            sSort c hi lsFun ps_raw (.inr r)).inst s' =
          ((Metalean.Checker.Value.recFieldBaseType L.E η sSort c r){lsFun}).subst (Fin.append ps_raw p_ord) := by
        unfold Metalean.Checker.Value.canonicalProjMotive Metalean.Checker.Value.canonicalRecProjMotive
        rw [Expr.inst, Expr.subst_subst]
        apply Expr.subst_eq_of_agrees_on_mentions
        intro w hw
        rw [Expr.mentions_instL] at hw
        cases w using Fin.addCases with
        | left p => simp only [Subst.comp, Fin.append_left, Expr.wk_subst_extend, Expr.subst_id]
        | right j =>
          have hment : (Metalean.Checker.Value.recFieldBaseType L.E η sSort c r).mentions
              ⟨ι.nparams + j.val, by omega⟩ = true := by simpa [Fin.natAdd] using hw
          simp only [Subst.comp, Fin.append_right, hment, ↓reduceIte]
          change (Metalean.Checker.Value.canonicalProjTerm L.E η (Head.here.map L.pre.sigs) sSort c hi lsFun
            (((L.E.get η).block.ctors sSort c).ordinary j).level{lsFun}
            (fun p => (ps_raw p).wk) (.inl j) (.var (Fin.last m))).subst (Subst.id.extend s') = _
          rw [Metalean.Checker.Value.canonicalProjTerm_subst]
          simp only [Expr.subst_var, Subst.extend_last]
          congr 1; funext p; exact Expr.inst_wk (ps_raw p) s'
      rwa [htyEq] at ht
    let σ_canon : Subst L.ζ L.ps.length (ι.nparams + arity) m := fun v =>
      if hv : v.val < ι.nparams then ps_raw ⟨v.val, hv⟩
      else if hf : v.val - ι.nparams < (ι.ctors sSort c).nfields then p_ord ⟨v.val - ι.nparams, hf⟩
      else p_rec ⟨v.val - ι.nparams - (ι.ctors sSort c).nfields, by have := v.isLt; omega⟩
    have hfieldTeleWF := (L.hE.inductiveWF η).fieldTele sSort c hΓpOk (generic_ps_typed_pt L.hE lsFun)
    have hcanon_wf : L.E[Γ] ⊢ σ_canon ⊣
        ((L.E.get η).block.params{lsFun} ++
          ((((L.E.get η).block.ctors sSort c).fieldTele (L.E.get η).block η lsFun .var).castEnd (Nat.add_assoc ..))) := by
      have hraw : L.E[Γ] ⊢ (fun v : Fin (ι.nparams + (ι.ctors sSort c).nfields + (ι.ctors sSort c).nrecFields) =>
            σ_canon ⟨v.val, by have := v.isLt; omega⟩) ⊣
          ((L.E.get η).block.params{lsFun} ++
            (((L.E.get η).block.ctors sSort c).fieldTele (L.E.get η).block η lsFun .var)) := by
        rw [Ctor.fieldTele, ← Tele.append_assoc]
        have hordTeleEq : ((L.E.get η).block.ctors sSort c).ordinaryFieldTele η lsFun .var =
            ((L.E.get η).block.ctors sSort c).ordinaryTele{lsFun} := by
          unfold Ctor.ordinaryFieldTele Ctor.ordinaryFieldTeleAux Ctor.ordinaryTele
          have hsubId : ∀ {a b : Nat} (Δ : Metalean.Ctx L.ζ L.ps.length a (a + b)),
              Metalean.Ctx.substN (Subst.id : Subst L.ζ L.ps.length a a) b Δ = Δ := by
            intro a b Δ
            induction Δ using Tele.addInduction with
            | nil => rfl
            | snoc k Δ' t ih =>
              simp only [Metalean.Ctx.substN, ih]
              congr 1
              have hlift : ∀ j : Nat, Subst.liftN (Subst.id : Subst L.ζ L.ps.length a a) j = Subst.id := by
                intro j
                induction j with
                | zero => rfl
                | succ j' ihj =>
                  funext w; cases w using Fin.lastCases with
                  | last => simp [Subst.liftN, Subst.lift_last, Subst.id]
                  | cast u =>
                    change (Subst.liftN (Subst.id : Subst L.ζ L.ps.length a a) j').lift u.castSucc = Subst.id u.castSucc
                    rw [ihj, Subst.lift_castSucc]
                    simp [Subst.id, Expr.wk, Expr.wkFrom, Expr.rename.var, Ren.wkFrom]
              rw [hlift k, Expr.subst_id]
          exact hsubId _
        have hrec_tele := (TeleWF.of_append (by simpa [Ctor.fieldTele] using hfieldTeleWF)).2
        have hord_wf' : L.E[Γ] ⊢ Fin.append ps_raw p_ord ⊣
            ((L.E.get η).block.params{lsFun} ++ ((L.E.get η).block.ctors sSort c).ordinaryFieldTele η lsFun .var) := by
          rw [hordTeleEq, ← Metalean.Ctx.instL_append]; exact hord_wf
        have h1 : L.E[Γ] ⊢ Fin.append (Fin.append ps_raw p_ord) p_rec ⊣
            (((L.E.get η).block.params{lsFun} ++ ((L.E.get η).block.ctors sSort c).ordinaryFieldTele η lsFun .var) ++
              ((L.E.get η).block.ctors sSort c).recursiveFieldTele (L.E.get η).block η lsFun
                (fun i => (Expr.var i).wkN (ι.ctors sSort c).nfields)
                (Expr.boundVars ι.nparams (ι.ctors sSort c).nfields 0)) := by
          refine SubstEq.extendFamily hrec_tele hord_wf' fun r => ?_
          rw [Ctor.recursiveFieldTeleAux, Metalean.Ctx.entry_ofTypes,
            Expr.wkN_subst_append, RecField.instantiatedType_subst]
          have hpsW : (fun p : Fin ι.nparams => ((Subst.id p).wkN (ι.ctors sSort c).nfields).subst (Fin.append ps_raw p_ord)) = ps_raw := by
            funext p
            rw [Expr.wkN_eq_rename, Expr.rename_subst]
            simp [Subst.id, Subst.precomp, Ren.wkN, Expr.subst_var, Fin.append_left]
          have hbdW : Subst.comp
              (Fin.append (fun p : Fin ι.nparams => (Subst.id p).wkN (ι.ctors sSort c).nfields)
                (Expr.boundVars ι.nparams (ι.ctors sSort c).nfields 0))
              (Fin.append ps_raw p_ord) = Fin.append ps_raw p_ord := by
            funext v
            cases v using Fin.addCases with
            | left p =>
              simp only [Subst.comp, Fin.append_left]
              rw [Expr.wkN_eq_rename, Expr.rename_subst]
              simp [Subst.id, Subst.precomp, Ren.wkN, Expr.subst_var, Fin.append_left]
            | right j =>
              simp [Subst.comp, Fin.append_right, Expr.boundVars, Expr.subst_var]
          rw [hpsW, hbdW]
          exact hrec_ty r
        have hσEq : Fin.append (Fin.append ps_raw p_ord) p_rec =
            (fun v : Fin (ι.nparams + (ι.ctors sSort c).nfields + (ι.ctors sSort c).nrecFields) =>
              σ_canon ⟨v.val, by have := v.isLt; omega⟩) := by
          funext v
          cases v using Fin.addCases with
          | left v0 =>
            cases v0 using Fin.addCases with
            | left p => simp [Fin.append_left, σ_canon, p.isLt]
            | right j =>
              simp [Fin.append_left, Fin.append_right, σ_canon,
                Nat.not_lt.mpr (Nat.le_add_right ι.nparams j.val), j.isLt]
          | right r =>
            simp [Fin.append_right, σ_canon,
              show ¬ (ι.nparams + (ι.ctors sSort c).nfields + r.val < ι.nparams) by omega,
              show ¬ ((ι.nparams + (ι.ctors sSort c).nfields + r.val) - ι.nparams < (ι.ctors sSort c).nfields) by omega,
              show (ι.nparams + (ι.ctors sSort c).nfields + r.val) - ι.nparams - (ι.ctors sSort c).nfields = r.val by omega]
        rwa [hσEq] at h1
      have hcastWf : ∀ {a b : Nat} (heq : a = b) (Δ : Metalean.Ctx L.ζ L.ps.length 0 a)
          (σ : Subst L.ζ L.ps.length b m),
          (L.E[Γ] ⊢ (fun v : Fin a => σ ⟨v.val, heq ▸ v.isLt⟩) ⊣ Δ) →
          L.E[Γ] ⊢ σ ⊣ Δ.castEnd heq := by
        rintro _ _ rfl _ _ h; exact h
      have hteleCast : ((L.E.get η).block.params{lsFun} ++
          ((((L.E.get η).block.ctors sSort c).fieldTele (L.E.get η).block η lsFun .var).castEnd (Nat.add_assoc ..))) =
          (((L.E.get η).block.params{lsFun} ++
            (((L.E.get η).block.ctors sSort c).fieldTele (L.E.get η).block η lsFun .var))).castEnd (Nat.add_assoc ..) :=
        (tele_castEnd_append_aux (Nat.add_assoc ..) _ _).symm
      rw [hteleCast]
      exact hcastWf (Nat.add_assoc ..) _ σ_canon hraw
    have hinvWf := Layered.Nbe.exchange_invSubst hEx lsFun
    have hcomp := hinvWf.comp hcanon_wf
    have hcompEq : Subst.comp perm.invSubst σ_canon = Fin.append ps_raw projs_all := by
      funext v
      cases v using Fin.addCases with
      | left p =>
        simp only [Subst.comp, Metalean.Checker.Value.Perm.invSubst, Metalean.Checker.Value.Perm.invRen,
          Fin.val_castAdd, p.isLt, ↓reduceDIte, Expr.subst_var]
        dsimp only [σ_canon]
        simp only [p.isLt, ↓reduceDIte]
        exact (Fin.append_left ps_raw projs_all p).symm
      | right j =>
        simp only [Subst.comp, Metalean.Checker.Value.Perm.invSubst, Metalean.Checker.Value.Perm.invRen,
          Fin.natAdd, Nat.not_lt.mpr (Nat.le_add_right ι.nparams j.val), ↓reduceDIte,
          Nat.add_sub_cancel_left, Expr.subst_var]
        have hRhs : Fin.append ps_raw projs_all (Fin.natAdd ι.nparams j) = projs_all j := Fin.append_right _ _ _
        change σ_canon ⟨ι.nparams + (perm.toMeta j).val, _⟩ = Fin.append ps_raw projs_all (Fin.natAdd ι.nparams j)
        rw [hRhs]
        dsimp only [σ_canon, projs_all]
        by_cases hlt : (perm.toMeta j).val < (ι.ctors sSort c).nfields
        · simp only [Nat.not_lt.mpr (Nat.le_add_right ι.nparams _), ↓reduceDIte,
            Nat.add_sub_cancel_left, hlt]
          have hsf : splitFields (perm.toMeta j) = .inl ⟨(perm.toMeta j).val, hlt⟩ := by
            simp only [splitFields, hlt, ↓reduceDIte]
          have hvEq : (hGP_all j).choose = (((L.E.get η).block.ctors sSort c).ordinary ⟨(perm.toMeta j).val, hlt⟩).level{lsFun} := by
            have h1' : Metalean.Checker.Value.GenericProjOK L.E η (Head.here.map L.pre.sigs)
                sSort c hi lsFun (hGP_all j).choose (.inl ⟨(perm.toMeta j).val, hlt⟩) :=
              hsf ▸ (hGP_all j).choose_spec
            exact Metalean.Checker.Value.GenericProjOK.level_unique L.hE h1' (hGP_ord ⟨(perm.toMeta j).val, hlt⟩)
          rw [hvEq, hsf]
        · simp only [Nat.not_lt.mpr (Nat.le_add_right ι.nparams _), ↓reduceDIte,
            Nat.add_sub_cancel_left, hlt]
          set r : Fin (ι.ctors sSort c).nrecFields := ⟨(perm.toMeta j).val - (ι.ctors sSort c).nfields, by
            have := (perm.toMeta j).isLt; omega⟩
          have hsf : splitFields (perm.toMeta j) = .inr r := by
            simp only [splitFields, hlt, ↓reduceDIte, r]
          have hvEq : (hGP_all j).choose = (hGP_rec r).choose := by
            have h1' : Metalean.Checker.Value.GenericProjOK L.E η (Head.here.map L.pre.sigs)
                sSort c hi lsFun (hGP_all j).choose (.inr r) :=
              hsf ▸ (hGP_all j).choose_spec
            exact Metalean.Checker.Value.GenericProjOK.level_unique L.hE h1' (hGP_rec r).choose_spec
          rw [hvEq, hsf]
    rwa [hcompEq] at hcomp

private theorem recursiveField_generic {L : LogicalWorld}
    {ι : IndSig} {η : Head L.ζ (.inductive ι)} {sSort : Fin ι.nsorts}
    {c : Fin (ι.nctors sSort)}
    {hi : IsEmpty (Fin (ι.nindices sSort))}
    {lsFun : Fin ι.nlevels → Level L.ps.length}
    (hc_uniq : ∀ c' : Fin (ι.nctors sSort), c' = c)
    (hRecLe : ∀ (s' : Fin ι.nsorts) (c' : Fin (ι.nctors s')) (r : Fin (ι.ctors s' c').nrecFields),
        ∃ u : Level ι.nlevels,
          (L.E[(L.E.get η).block.params ++ ((L.E.get η).block.ctors s' c').ordinaryTele] ⊢
            Metalean.Checker.Value.recFieldBaseType L.E η s' c' r : .sort u) ∧
          u ≤ (L.E.get η).block.level)
    (hRecAllowed : ∀ {u : Level ι.nlevels}, u ≤ (L.E.get η).block.level →
      (L.E.get η).block.RecAllowed lsFun (u{lsFun}))
    (hGP_ord : ∀ (f : Fin (ι.ctors sSort c).nfields),
      Metalean.Checker.Value.GenericProjOK L.E η (Head.here.map L.pre.sigs) sSort c hi lsFun
        (((L.E.get η).block.ctors sSort c).ordinary f).level{lsFun} (.inl f)) :
    ∀ (r : Fin (ι.ctors sSort c).nrecFields),
    ∃ v_r : Level L.ps.length,
      Metalean.Checker.Value.GenericProjOK L.E η (Head.here.map L.pre.sigs) sSort c hi lsFun v_r (.inr r) := by
  have hU := L.punitBlock
  intro r
  obtain ⟨u_r, hu_r_ty, hu_r_le⟩ := hRecLe sSort c r
  have hps₀ := generic_ps_typed_pt (η := η) L.hE lsFun
  have hps₁ : ∀ p, L.E[(L.E.get η).block.params{lsFun}.snoc (.ind η sSort lsFun Subst.id hi.elim)] ⊢
      ((Subst.id : Subst L.ζ L.ps.length ι.nparams ι.nparams) p).wk :
      (L.E.get η).block.paramType lsFun (fun q => ((Subst.id : Subst L.ζ L.ps.length ι.nparams ι.nparams) q).wk) p := by
    intro p
    have h1 := (hps₀ p).wk (.ind η sSort lsFun Subst.id hi.elim)
    simpa only [Expr.wk, Inductive.paramType_wkFrom] using h1
  let fds : Fin (ι.ctors sSort c).nfields → Expr L.ζ L.ps.length (ι.nparams + 1) := fun j =>
    Metalean.Checker.Value.canonicalProjTerm L.E η (Head.here.map L.pre.sigs) sSort c hi lsFun
      (((L.E.get η).block.ctors sSort c).ordinary j).level{lsFun}
      (fun p => ((Subst.id : Subst L.ζ L.ps.length ι.nparams ι.nparams) p).wk) (.inl j) (.var (Fin.last ι.nparams))
  have hσ : L.E[(L.E.get η).block.params{lsFun}.snoc (.ind η sSort lsFun Subst.id hi.elim)] ⊢
      Fin.append (fun p => ((Subst.id : Subst L.ζ L.ps.length ι.nparams ι.nparams) p).wk) fds ⊣
      ((L.E.get η).block.params ++ ((L.E.get η).block.ctors sSort c).ordinaryTele){lsFun} := by
    refine Ctor.forall_ordinarySubst (le_refl _) hps₁ fun prior => ?_
    have hgt := (hGP_ord prior).generic_hasType L.hE
    have htyEq : Metalean.Checker.Value.canonicalOrdProjMotive L.E η (Head.here.map L.pre.sigs)
          sSort c hi lsFun Subst.id prior =
        ((((L.E.get η).block.ctors sSort c).ordinary prior).type{lsFun}).subst
          (Fin.append (fun p => ((Subst.id : Subst L.ζ L.ps.length ι.nparams ι.nparams) p).wk)
            fun prev : Fin prior.val => fds (prev.castLE prior.isLt.le)) := by
      unfold Metalean.Checker.Value.canonicalOrdProjMotive
      apply Expr.subst_eq_of_agrees_on_mentions
      intro w hw
      rw [Expr.mentions_instL] at hw
      cases w using Fin.addCases with
      | left p => simp [Fin.append_left]
      | right j =>
        simp only [Fin.append_right]
        have hment : (((L.E.get η).block.ctors sSort c).ordinary prior).type.mentions
            ⟨ι.nparams + j.val, by omega⟩ = true := by simpa [Fin.natAdd] using hw
        simp only [hment, ↓reduceIte]; rfl
    change L.E[_] ⊢ _ : Metalean.Checker.Value.canonicalOrdProjMotive _ _ _ _ _ _ _ _ prior at hgt
    rwa [htyEq] at hgt
  have hmRaw := (hu_r_ty.instLevel lsFun).substitution hσ
  have hmotive_r : L.E[(L.E.get η).block.params{lsFun}.snoc (.ind η sSort lsFun Subst.id hi.elim)] ⊢
      Metalean.Checker.Value.canonicalProjMotive L.E η (Head.here.map L.pre.sigs) sSort c hi lsFun
        Subst.id (.inr r) : .sort (u_r{lsFun}) := by
    have htyEq : ((Metalean.Checker.Value.recFieldBaseType L.E η sSort c r){lsFun}).subst
          (Fin.append (fun p => ((Subst.id : Subst L.ζ L.ps.length ι.nparams ι.nparams) p).wk) fds) =
        Metalean.Checker.Value.canonicalProjMotive L.E η (Head.here.map L.pre.sigs) sSort c hi lsFun
          Subst.id (.inr r) := by
      simp only [Metalean.Checker.Value.canonicalProjMotive, Metalean.Checker.Value.canonicalRecProjMotive]
      apply Expr.subst_eq_of_agrees_on_mentions
      intro w hw
      rw [Expr.mentions_instL] at hw
      cases w using Fin.addCases with
      | left p => simp [Fin.append_left]
      | right j =>
        simp only [Fin.append_right]
        have hment : (Metalean.Checker.Value.recFieldBaseType L.E η sSort c r).mentions
            ⟨ι.nparams + j.val, by omega⟩ = true := by simpa [Fin.natAdd] using hw
        simp only [hment, ↓reduceIte]; rfl
    rwa [htyEq] at hmRaw
  exact ⟨u_r{lsFun}, Metalean.Checker.Value.GenericProjOK.mk_of_earlier L.hE hU hc_uniq
    (hRecAllowed hu_r_le) hmotive_r fun j _ => hGP_ord j⟩

/-- Branch 1 (non-`Prop` structure) of `sound_projType`. -/
private theorem sound_projType_nonprop {W : World} {g : GenContextC} {Δ : Ctx}
    {s : CVal} {n : Std.U32} {i : Nat} {τ : CVal}
    {prop : Bool} {T1 T2 P : CVal}
    {L : LogicalWorld} {dep m : Nat}
    {Γ : Metalean.Ctx L.ζ L.ps.length 0 m} {ρ : VarMap L.ζ L.ps.length m}
    {s' T1' : Expr L.ζ L.ps.length m}
    {occI : Occurrence}
    {ι : IndSig} {η : Head L.ζ (.inductive ι)} {sSort : Fin ι.nsorts}
    {dec : IndBlockDecor L.E η} {c : Fin (ι.nctors sSort)}
    {hi : IsEmpty (Fin (ι.nindices sSort))}
    {lsFun : Fin ι.nlevels → Level L.ps.length}
    {ps_raw : Fin ι.nparams → Expr L.ζ L.ps.length m}
    (hLpf : WorldAgreesC W g (Form.inputNames W Δ (.projFields s n prop 0 i T1 T2)) L)
    (hLw2 : WorldAgreesC W g (Form.inputNames W Δ (.whnf T2 P)) L)
    (hLdom : WorldAgreesC W g (Form.inputNames W Δ (.dom P τ)) L)
    (hΓ : L.E[Γ] ⊢ ok) (hρ : RigidDomBelow ρ.rigid dep)
    (hloc : LocalsPartialOK W L Γ ρ Δ.locals)
    (hsB : s.Below dep) (hT1B : T1.Below dep)
    (hsRep : RepC W L Γ ρ s s')
    (hs_ind : L.E[Γ] ⊢ s' : .ind η sSort lsFun ps_raw hi.elim)
    (hps_raw : ∀ p, L.E[Γ] ⊢ ps_raw p : (L.E.get η).block.paramType lsFun ps_raw p)
    (hΓpOk : L.E[(L.E.get η).block.params{lsFun}] ⊢ ok)
    (hresI : L.B.resolve n = some occI)
    (hcoI : L.B.coord occI = some (.ind η sSort))
    (hdec : L.B.indDecor η = some dec)
    (hc_uniq : ∀ c' : Fin (ι.nctors sSort), c' = c)
    (hEx : Leap.SessionTheory.RowFieldExchange L.E η dec (.inl sSort) c)
    (hLevelLe : (L.E.get η).block.level ≠ .zero →
      (∀ (s' : Fin ι.nsorts) (c' : Fin (ι.nctors s')) (f : Fin (ι.ctors s' c').nfields),
        (((L.E.get η).block.ctors s' c').ordinary f).level ≤ (L.E.get η).block.level) ∧
      (∀ (s' : Fin ι.nsorts) (c' : Fin (ι.nctors s')) (r : Fin (ι.ctors s' c').nrecFields),
        ∃ u : Level ι.nlevels,
          (L.E[(L.E.get η).block.params ++ ((L.E.get η).block.ctors s' c').ordinaryTele] ⊢
            Metalean.Checker.Value.recFieldBaseType L.E η s' c' r : .sort u) ∧
          u ≤ (L.E.get η).block.level))
    (hT1Rep : RepC W L Γ ρ T1 T1')
    (hT1_eq : L.E[Γ] ⊢ T1' ≡
      (((dec.srcFields (.inl sSort) c){lsFun}).pi
        (Metalean.Checker.Value.ctorHeadSpec L.E η sSort c lsFun (dec.ctorPerm (.inl sSort) c)
          ((dec.srcFields (.inl sSort) c){lsFun})).ret).subst ps_raw typ)
    (hlv0 : (L.E.get η).block.level ≠ .zero)
    (ihPF : SoundnessMotive W g Δ (.projFields s n prop 0 i T1 T2))
    (ihWhnf2 : SoundnessMotive W g Δ (.whnf T2 P))
    (hIsPi : IsPi P)
    (ihDom : SoundnessMotive W g Δ (.dom P τ)) :
    τ.Below dep ∧
    ∃ (p' τ' : Expr L.ζ L.ps.length m),
      CHeadRep W L Γ ρ (.proj n i s) p' ∧
      RepC W L Γ ρ τ τ' ∧
      L.E[Γ] ⊢ p' : τ' := by
  let arity := ι.allCtorArity (.inl sSort) c
  let perm := dec.ctorPerm (.inl sSort) c
  let srcF := (dec.srcFields (.inl sSort) c){lsFun}
  let HC := Metalean.Checker.Value.ctorHeadSpec L.E η sSort c lsFun perm srcF
  have hU : (L.E.get (Head.here.map L.pre.sigs)).block = Metalean.Checker.Value.PUnit.block := L.punitBlock
  obtain ⟨hOrdLe, hRecLe⟩ := hLevelLe hlv0
  have hRecAllowed : ∀ {u : Level ι.nlevels}, u ≤ (L.E.get η).block.level →
      (L.E.get η).block.RecAllowed lsFun (u{lsFun}) := by
    intro u hle
    right; intro ν
    have h := hle (Level.eval ν ∘ lsFun)
    rw [Level.eval_imax, Level.eval_inst, Level.eval_inst]
    by_cases h0 : (L.E.get η).block.level.eval (Level.eval ν ∘ lsFun) = 0
    · rw [h0] at h ⊢; simp [Nat.imax]; omega
    · simp only [Nat.imax, h0, ↓reduceIte]; exact Nat.le_max_left _ _
  have hGP_ord : ∀ (f : Fin (ι.ctors sSort c).nfields),
      Metalean.Checker.Value.GenericProjOK L.E η (Head.here.map L.pre.sigs) sSort c hi lsFun
        (((L.E.get η).block.ctors sSort c).ordinary f).level{lsFun} (.inl f) := fun f =>
    Metalean.Checker.Value.GenericProjOK.of_allRecAllowed L.hE hU hc_uniq f
      (fun j _ => hRecAllowed (hOrdLe sSort c j))
  have hGP_rec := recursiveField_generic (hi := hi) hc_uniq hRecLe hRecAllowed hGP_ord
  have hGP_all : ∀ (j : Fin arity),
      ∃ v_j : Level L.ps.length,
        Metalean.Checker.Value.GenericProjOK L.E η (Head.here.map L.pre.sigs) sSort c hi lsFun v_j
          (splitFields (perm.toMeta j)) := fun j => by
    cases hsf : splitFields (perm.toMeta j) with
    | inl f => exact ⟨_, hGP_ord f⟩
    | inr r => exact hGP_rec r
  let projs_all : Fin arity → Expr L.ζ L.ps.length m := fun j =>
    Metalean.Checker.Value.canonicalProjTerm L.E η (Head.here.map L.pre.sigs) sSort c hi lsFun
      (hGP_all j).choose ps_raw (splitFields (perm.toMeta j)) s'
  have hprojs_rep : ∀ (j : Fin arity), CHeadRep W L Γ ρ (.proj n j.val s) (projs_all j) := fun j =>
    CHeadRep.proj hresI hcoI hdec hc_uniq j.isLt rfl hsRep hs_ind (fun _ => trivial)
      (hGP_all j).choose_spec (fun q _ hqt _ => hGP_all ⟨q, hqt⟩)
  -- Build `hxs_wf : L.E[Γ] ⊢ Fin.append ps_raw projs_all ⊣ (params{lsFun} ++ srcF)`!
  have hxs_wf := canonicalProjections_wf hs_ind hps_raw hΓpOk hEx hGP_ord hGP_rec hGP_all
  -- Now run `ihPF` with `pis = none`!
  let ΘL : Metalean.Ctx L.ζ L.ps.length 0 (ι.nparams + arity) := (L.E.get η).block.params{lsFun} ++ srcF
  let subAt : (f : Nat) → f ≤ arity → Subst L.ζ L.ps.length (ι.nparams + f) m := fun f hf v =>
    if hv : v.val < ι.nparams then ps_raw ⟨v.val, hv⟩
    else projs_all ⟨v.val - ι.nparams, by have := v.isLt; omega⟩
  have hproj_ty_entry : ∀ (f : Nat) (hf : f < arity),
      L.E[Γ] ⊢ projs_all ⟨f, hf⟩ :
        (ΘL.entry (p := ι.nparams + f) (by omega) (by omega)).subst (subAt f (Nat.le_of_lt hf)) := by
    intro f hf
    have hv := hxs_wf ⟨ι.nparams + f, by omega⟩
    have hval : (Fin.append ps_raw projs_all) ⟨ι.nparams + f, by omega⟩ = projs_all ⟨f, hf⟩ := by
      have h1 : (⟨ι.nparams + f, by omega⟩ : Fin (ι.nparams + arity)) = Fin.natAdd ι.nparams ⟨f, hf⟩ := rfl
      rw [h1, Fin.append_right]
    rw [hval] at hv
    rw [Metalean.Ctx.get_eq_entry_rename ΘL ⟨ι.nparams + f, by omega⟩ (ι.nparams + f) (by omega) rfl,
      Expr.rename_subst] at hv
    have hsubEq : Subst.precomp (Fin.append ps_raw projs_all) (fun slot : Var (ι.nparams + f) => slot.castLE (by omega)) =
        subAt f (Nat.le_of_lt hf) := by
      funext w
      simp only [Subst.precomp, subAt]
      by_cases hwp : w.val < ι.nparams
      · simp only [hwp, ↓reduceDIte]
        have h1 : (w.castLE (by omega) : Fin (ι.nparams + arity)) =
            Fin.castAdd arity ⟨w.val, hwp⟩ := Fin.ext rfl
        rw [h1, Fin.append_left]
      · simp only [hwp, ↓reduceDIte]
        have h1 : (w.castLE (by omega) : Fin (ι.nparams + arity)) =
            Fin.natAdd ι.nparams ⟨w.val - ι.nparams, by have := w.isLt; omega⟩ := Fin.ext (by simp; omega)
        rw [h1, Fin.append_right]
    rwa [hsubEq] at hv
  let PostNP : Expr L.ζ L.ps.length m → Prop :=
    if hiLt : i < arity then
      fun A => (∃ uA, L.E[Γ] ⊢ A : .sort uA) ∧
        ∀ D B u, (L.E[Γ] ⊢ A ≡ .forallE D B : .sort u) → L.E[Γ] ⊢ projs_all ⟨i, hiLt⟩ : D
    else
      fun A => (∃ uA, L.E[Γ] ⊢ A : .sort uA) ∧
        ∀ D B u, ¬ (L.E[Γ] ⊢ A ≡ .forallE D B : .sort u)
  have hPostNPCongr : ∀ A B u, (L.E[Γ] ⊢ A ≡ B : .sort u) → PostNP A → PostNP B := by
    intro A B u hAB hPA
    dsimp only [PostNP] at hPA ⊢
    by_cases hiLt : i < arity
    · simp only [hiLt, ↓reduceDIte] at hPA ⊢
      refine ⟨⟨u, hAB.right⟩, fun D B' u' hBpi => ?_⟩
      have huEq : u = u' := TypeEq.sort_inj L.hE hΓ (Defeq.uniqTy L.hE hΓ hAB.right hBpi.left)
      exact hPA.2 D B' u' ((huEq ▸ hAB).trans hBpi)
    · simp only [hiLt, ↓reduceDIte] at hPA ⊢
      refine ⟨⟨u, hAB.right⟩, fun D B' u' hBpi => ?_⟩
      have huEq : u = u' := TypeEq.sort_inj L.hE hΓ (Defeq.uniqTy L.hE hΓ hAB.right hBpi.left)
      exact hPA.2 D B' u' ((huEq ▸ hAB).trans hBpi)
  have hBuildNP : ∀ (rem : Nat) (f : Nat) (_ : i - f = rem) (hfi : f ≤ i) (hfa : f ≤ arity)
      (T_f : Expr L.ζ L.ps.length m),
      (L.E[Γ] ⊢ T_f ≡ (tailPi ΘL HC.ret (ι.nparams + f) (by omega) (by omega)).subst (subAt f hfa) typ) →
      ProjFieldsPermAux W L Γ ρ s n prop PostNP none rem f T_f := by
    intro rem
    induction rem with
    | zero =>
      intro f hrem hfi hfa T_f hEq
      rcases (show f = i by omega) with rfl
      dsimp only [PostNP]
      split
      · rename_i hiLt
        refine ⟨hEq.left, fun D B u hPi => ?_⟩
        rw [tailPi_step ΘL HC.ret (by omega) (by omega)] at hEq
        simp only [Expr.subst_forallE] at hEq
        have hte := (TypeEq.forallE_inj L.hE hΓ (hEq.symm.trans (.ofDefEq hPi))).1
        exact hte.conv (hproj_ty_entry f hiLt)
      · rename_i hiGe
        rcases (show f = arity by omega) with rfl
        rw [tailPi_end ΘL HC.ret] at hEq
        have hretEq : HC.ret.subst (subAt arity hfa) = .ind η sSort lsFun ps_raw hi.elim := by
          simp only [HC, Metalean.Checker.Value.ctorHeadSpec, Expr.subst_ind, Expr.subst_var]
          congr 1
          · funext p; simp [subAt, p.isLt]
          · funext x; exact hi.elim x
        rw [hretEq] at hEq
        exact ⟨hEq.left, fun D B u hPi => TypeEq_ind_ne_forallE L.hE hΓ (hEq.symm.trans (.ofDefEq hPi))⟩
    | succ rem' ihR =>
      intro f hrem hfi hfa T_f hEq D B u hTpi
      by_cases hlt : f < arity
      · rw [tailPi_step ΘL HC.ret (by omega) (by omega)] at hEq
        simp only [Expr.subst_forallE] at hEq
        have ⟨hDomEq, hCodEq⟩ := TypeEq.forallE_inj L.hE hΓ (hEq.symm.trans (.ofDefEq hTpi))
        have hpD : L.E[Γ] ⊢ projs_all ⟨f, hlt⟩ : D := hDomEq.conv (hproj_ty_entry f hlt)
        refine ⟨projs_all ⟨f, hlt⟩, hprojs_rep ⟨f, hlt⟩, hpD, ?_⟩
        have hCodInst : L.E[Γ] ⊢ B.subst (Subst.id.extend (projs_all ⟨f, hlt⟩)) ≡
            (tailPi ΘL HC.ret (ι.nparams + (f + 1)) (by omega) (by omega)).subst (subAt (f + 1) (by omega)) typ := by
          have h1 := TypeEq.instCongr hΓ (hproj_ty_entry f hlt) hCodEq
          have h2 : ((tailPi ΘL HC.ret (ι.nparams + f + 1) (by omega) (by omega)).subst (subAt f hfa).lift).inst
              (projs_all ⟨f, hlt⟩) =
              (tailPi ΘL HC.ret (ι.nparams + (f + 1)) (by omega) (by omega)).subst (subAt (f + 1) (by omega)) := by
            rw [Expr.inst, Expr.subst_subst, subst_comp_lift_extend]
            congr 1; funext v
            cases v using Fin.lastCases with
            | last =>
              simp [Subst.extend_last, subAt, Nat.not_lt.mpr (Nat.le_add_right ι.nparams f)]
            | cast w =>
              simp only [Subst.extend_castSucc, subAt, Fin.val_castSucc]
          rw [h2] at h1
          exact h1.symm
        exact ihR (f + 1) (by omega) (by omega) (by omega) _ hCodInst
      · exfalso
        rcases (show f = arity by omega) with rfl
        rw [tailPi_end ΘL HC.ret] at hEq
        have hretEq : HC.ret.subst (subAt arity hfa) = .ind η sSort lsFun ps_raw hi.elim := by
          simp only [HC, Metalean.Checker.Value.ctorHeadSpec, Expr.subst_ind, Expr.subst_var]
          congr 1
          · funext p; simp [subAt, p.isLt]
          · funext x; exact hi.elim x
        rw [hretEq] at hEq
        exact TypeEq_ind_ne_forallE L.hE hΓ (hEq.symm.trans (.ofDefEq hTpi))
  have hT1_tail : L.E[Γ] ⊢ T1' ≡
      (tailPi ΘL HC.ret (ι.nparams + 0) (by omega) (by omega)).subst (subAt 0 (Nat.zero_le arity)) typ := by
    have htail0 : tailPi ΘL HC.ret ι.nparams (by omega) (by omega) = srcF.pi HC.ret := by
      have h1 := tailPi_append_right ((L.E.get η).block.params{lsFun}) srcF HC.ret (Nat.le_refl _) (by omega)
      exact h1.trans (tailPi_eq_pi srcF HC.ret)
    have hsub0 : subAt 0 (Nat.zero_le arity) = ps_raw := funext fun p => by simp [subAt]
    simpa [htail0, hsub0] using hT1_eq
  have hPermNP : ProjFieldsPerm W L Γ ρ s n prop PostNP none 0 i T1' :=
    ⟨Nat.zero_le i, hBuildNP i 0 (by omega) (Nat.zero_le i) (Nat.zero_le arity) T1' hT1_tail⟩
  obtain ⟨hT2B, T2', hT2Rep, hPostT2⟩ :=
    ihPF.2 L hLpf dep Γ ρ T1' PostNP none hΓ hρ hloc hsB hT1B
      ⟨s', _, hsRep, hs_ind⟩ hPostNPCongr (fun _ _ _ h => by cases h)
      hT1Rep (fun _ => hT1_eq.left) hPermNP
  dsimp only [PostNP] at hPostT2
  split at hPostT2
  · rename_i hiLt
    obtain ⟨⟨uT2, hT2Sort⟩, hProjOfPi⟩ := hPostT2
    obtain ⟨hPB, P', hPRep, hT2P⟩ :=
      ihWhnf2.2 L hLw2 dep Γ ρ T2' hΓ hρ hloc hT2B hT2Rep ⟨.sort uT2, hT2Sort⟩
    obtain ⟨D_P, B_P, rfl⟩ : ∃ D_P B_P, P' = .forallE D_P B_P := by
      cases P with
      | pi _ _ _ | lamType _ _ _ => cases hPRep; exact ⟨_, _, rfl⟩
      | sort _ | nat _ | str _ | neutral _ _ | lam _ _ _ | unused => cases hIsPi
    have hT2P' := hT2P (.sort uT2) hT2Sort
    have hp_DP : L.E[Γ] ⊢ projs_all ⟨i, hiLt⟩ : D_P := hProjOfPi D_P B_P uT2 hT2P'
    have ⟨⟨uD, hDP_sort⟩, _⟩ := Defeq.forallE_inv hT2P'.right
    obtain ⟨hτB, τ', hτRep, hDP_τ⟩ :=
      ihDom.2.1 L hLdom dep Γ ρ D_P B_P hΓ hρ hloc hPB (Or.inl hPRep) ⟨uD, hDP_sort⟩
    exact ⟨hτB, projs_all ⟨i, hiLt⟩, τ', hprojs_rep ⟨i, hiLt⟩, hτRep,
      Defeq.defeqDF (hDP_τ uD hDP_sort) hp_DP⟩
  · rename_i hiGe
    obtain ⟨⟨uT2, hT2Sort⟩, hNoPi⟩ := hPostT2
    obtain ⟨_, P', hPRep, hT2P⟩ :=
      ihWhnf2.2 L hLw2 dep Γ ρ T2' hΓ hρ hloc hT2B hT2Rep ⟨.sort uT2, hT2Sort⟩
    obtain ⟨D_P, B_P, rfl⟩ : ∃ D_P B_P, P' = .forallE D_P B_P := by
      cases P with
      | pi _ _ _ | lamType _ _ _ => cases hPRep; exact ⟨_, _, rfl⟩
      | sort _ | nat _ | str _ | neutral _ _ | lam _ _ _ | unused => cases hIsPi
    exact absurd (hT2P (.sort uT2) hT2Sort) (hNoPi D_P B_P uT2)

/-- Full soundness preservation for `Derives.projType` (`MotiveProjType`).
Dispatches cleanly to `sound_projType_prop` (Branch 2, `(L.E.get η).block.level = .zero`) and
`sound_projType_nonprop` (Branch 1, `(L.E.get η).block.level ≠ .zero`). -/
theorem sound_projType {W : World} {g : GenContextC} {Δ : Ctx}
    {gr : Grade} {s st : CVal} {n : Std.U32} {i : Nat} {τ : CVal}
    {ls : List Lvl} {cs : nbe.Class} {sargs : List CVal}
    {d : DeclInfo} {params indices : Std.Usize} {ctors : alloc.vec.Vec Std.U32}
    {rec refl : Bool} {nst : Std.Usize} {all : alloc.vec.Vec Std.U32} {res idx ctor : Std.U32}
    {prop : Bool} {T0 T1 T2 P : CVal}
    (ihWhnf1 : SoundnessMotive W g Δ (.whnf st (.neutral (.const n ls cs) sargs)))
    (hdecl : W.decl n = some d)
    (hkind : d.kind = .Inductive params indices ctors rec refl nst all res idx)
    (hctors : ctors.val = [ctor])
    (hidxLen : indices = 0#usize ∧ sargs.length = params.val)
    (ihPP : SoundnessMotive W g Δ (.projProp gr (.neutral (.const n ls cs) sargs) prop))
    (hdCT : Derives W Δ (.constType ctor ls T0))
    (ihCT : SoundnessMotive W g Δ (.constType ctor ls T0))
    (hdIM : Derives W Δ (.instMany T0 (sargs.take params.val) T1))
    (ihIM : SoundnessMotive W g Δ (.instMany T0 (sargs.take params.val) T1))
    (hdPF : Derives W Δ (.projFields s n prop 0 i T1 T2))
    (ihPF : SoundnessMotive W g Δ (.projFields s n prop 0 i T1 T2))
    (hdWhnf2 : Derives W Δ (.whnf T2 P))
    (ihWhnf2 : SoundnessMotive W g Δ (.whnf T2 P))
    (hIsPi : IsPi P)
    (ihDom : SoundnessMotive W g Δ (.dom P τ))
    (ihGuard : SoundnessMotive W g Δ (.propGuard prop τ)) :
    SoundnessMotive W g Δ (.projType gr s st n i τ) := by
  have hmemCtor : ctor ∈ ctors.val := by simp [hctors]
  have htakeEq : sargs.take params.val = sargs := List.take_of_length_le (Nat.le_of_eq hidxLen.2)
  have hfoot_w1 : ∀ x, Form.inputNames W Δ (.whnf st (.neutral (.const n ls cs) sargs)) x →
      Form.inputNames W Δ (.projType gr s st n i τ) x := by
    intro x hx; rcases hx with hx | hx
    · exact .inl hx
    · exact .inr (.inr (.inl hx))
  have hfoot_pp : ∀ x, Form.inputNames W Δ (.projProp gr (.neutral (.const n ls cs) sargs) prop) x →
      CFootprint W g (Form.inputNames W Δ (.projType gr s st n i τ)) x := by
    intro x hx; rcases hx with hx | hx
    · exact .ofKey (.inl hx)
    · exact cFootprint_mono hfoot_w1 (ihWhnf1.1 x hx)
  have hfoot_ct : ∀ x, Form.inputNames W Δ (.constType ctor ls T0) x →
      CFootprint W g (Form.inputNames W Δ (.projType gr s st n i τ)) x := by
    intro x hx; rcases hx with hx | rfl
    · exact .ofKey (.inl hx)
    · exact .step (.ofKey (.inr (.inr (.inr rfl)))) (.indCtor hdecl hkind hmemCtor)
  have hfoot_im : ∀ x, Form.inputNames W Δ (.instMany T0 (sargs.take params.val) T1) x →
      CFootprint W g (Form.inputNames W Δ (.projType gr s st n i τ)) x := by
    intro x hx; rcases hx with hx | hx | ⟨v, hv, hvn⟩
    · exact .ofKey (.inl hx)
    · exact cFootprint_bind hfoot_ct (ihCT.1 x hx)
    · exact cFootprint_mono hfoot_w1 (ihWhnf1.1 x (.neuSpine (List.mem_of_mem_take hv) hvn))
  have hfoot_pf : ∀ x, Form.inputNames W Δ (.projFields s n prop 0 i T1 T2) x →
      CFootprint W g (Form.inputNames W Δ (.projType gr s st n i τ)) x := by
    intro x hx; rcases hx with hx | hx | rfl | hx
    · exact .ofKey (.inl hx)
    · exact .ofKey (.inr (.inl hx))
    · exact .ofKey (.inr (.inr (.inr rfl)))
    · exact cFootprint_bind hfoot_im (ihIM.1 x hx)
  have hfoot_w2 : ∀ x, Form.inputNames W Δ (.whnf T2 P) x →
      CFootprint W g (Form.inputNames W Δ (.projType gr s st n i τ)) x := by
    intro x hx; rcases hx with hx | hx
    · exact .ofKey (.inl hx)
    · exact cFootprint_bind hfoot_pf (ihPF.1 x hx)
  have hfoot_dom : ∀ x, Form.inputNames W Δ (.dom P τ) x →
      CFootprint W g (Form.inputNames W Δ (.projType gr s st n i τ)) x := by
    intro x hx; rcases hx with hx | hx
    · exact .ofKey (.inl hx)
    · exact cFootprint_bind hfoot_w2 (ihWhnf2.1 x hx)
  have hfoot_guard : ∀ x, Form.inputNames W Δ (.propGuard prop τ) x →
      CFootprint W g (Form.inputNames W Δ (.projType gr s st n i τ)) x := by
    intro x hx; rcases hx with hx | hx
    · exact .ofKey (.inl hx)
    · exact cFootprint_bind hfoot_dom (ihDom.1 x hx)
  refine ⟨fun x hx => cFootprint_bind hfoot_dom (ihDom.1 x hx), ?_⟩
  intro L hL dep m Γ ρ s' st' hΓ hρ hloc hsB hstB hsRep hstRep hs_st hIO_proj
  have hLw1 := hL.of_sub hfoot_w1
  have hLpp := hL.mono hfoot_pp
  have hLct := hL.mono hfoot_ct
  have hLim := hL.mono hfoot_im
  have hLpf := hL.mono hfoot_pf
  have hLw2 := hL.mono hfoot_w2
  have hLdom := hL.mono hfoot_dom
  have hLguard := hL.mono hfoot_guard
  have ⟨uSt, hst'Sort⟩ := hs_st.regular
  obtain ⟨hneuB, neu', hneuRep, hst_neu⟩ :=
    ihWhnf1.2 L hLw1 dep Γ ρ st' hΓ hρ hloc hstB hstRep ⟨.sort uSt, hst'Sort⟩
  have hst_neu' := hst_neu (.sort uSt) hst'Sort
  have hs_neu : L.E[Γ] ⊢ s' : neu' := Defeq.defeqDF hst_neu' hs_st
  cases hneuRep with
  | @neutral _ _ hind' sargs' hIndHead hlenSargs hsargsRep =>
    cases hIndHead with
    | @const _ _ _ occI rcI lvList tI hresI hcoI hlsI hdenI =>
      obtain ⟨rcI', _, _, _, hcoI', _, _, _, _, _, hindInfo, _, _, _⟩ :=
        hL.declSound n d occI hdecl hresI
      rw [hcoI] at hcoI'; cases hcoI'
      obtain ⟨ι, η, sSort, dec, rfl, hdec, hnpEq, hniEq, _, ⟨hctLen, hctRes⟩, _, hExch0, hLevelLe, _⟩ :=
        hindInfo params indices ctors rec refl nst all res idx hkind
      simp only [denoteCoord, Option.map_eq_some_iff] at hdenI
      obtain ⟨lsFun, hlsFun, rfl⟩ := hdenI
      have hni0 : ι.nindices sSort = 0 := by rw [← hniEq, hidxLen.1]; rfl
      have hi : IsEmpty (Fin (ι.nindices sSort)) := ⟨fun x => by have := x.isLt; omega⟩
      have hct1 : ι.nctors sSort = 1 := by rw [← hctLen, hctors]; rfl
      let c : Fin (ι.nctors sSort) := ⟨0, by omega⟩
      have hc_uniq : ∀ c' : Fin (ι.nctors sSort), c' = c := fun c' => Fin.ext (by omega)
      let HI := Metalean.Checker.Value.indHeadSpec L.E η sSort lsFun
      have hHIarity : HI.arity = ι.nparams := by change ι.nparams + ι.nindices sSort = ι.nparams; omega
      have hsargsLen : sargs'.length = ι.nparams := by omega
      let ps_raw : Fin ι.nparams → Expr L.ζ L.ps.length m := fun p => sargs'[p.val]'(by omega)
      have hHIapps : applyArgs HI.term.wkClosed sargs' =
          HI.term.wkClosed.apps (fun j : Fin HI.arity => ps_raw ⟨j.val, by omega⟩) :=
        applyArgs_eq_apps HI.term.wkClosed sargs' (show sargs'.length = HI.arity by omega)
      have hneuBeta : L.E[Γ] ⊢ applyArgs HI.term.wkClosed sargs' ≡
          .ind η sSort lsFun ps_raw hi.elim : .sort uSt := by
        have htyHI : L.E[Γ] ⊢ HI.term.wkClosed.apps (fun j : Fin HI.arity => ps_raw ⟨j.val, by omega⟩) : .sort uSt := by
          have h1 : L.E[Γ] ⊢ applyArgs HI.term.wkClosed sargs' : .sort uSt := hst_neu'.right
          rwa [hHIapps] at h1
        have hsat := HI.term_saturate_defeq L.hE hΓ htyHI
        have hbody : HI.body.subst (fun j : Fin HI.arity => ps_raw ⟨j.val, by omega⟩) =
            .ind η sSort lsFun ps_raw hi.elim := by
          simp only [HI, Metalean.Checker.Value.indHeadSpec, Expr.subst_ind, Expr.subst_var]
          congr 1; funext j; exact hi.elim j
        rw [hbody] at hsat
        rwa [← hHIapps] at hsat
      have hs_ind : L.E[Γ] ⊢ s' : .ind η sSort lsFun ps_raw hi.elim := Defeq.defeqDF hneuBeta hs_neu
      obtain ⟨ps_raw0, _, hps_raw0, _, _⟩ := Defeq.ind_inv hneuBeta.right
      have hps_raw : ∀ p, L.E[Γ] ⊢ ps_raw p : (L.E.get η).block.paramType lsFun ps_raw p := fun p =>
        ((L.hE.inductiveWF η).paramType_congr p hps_raw0).conv (hps_raw0 p).right
      have hps_wf : L.E[Γ] ⊢ ps_raw ⊣ (L.E.get η).block.params{lsFun} := Inductive.paramSubstEq hps_raw
      obtain ⟨occC, hresC, hcoC⟩ := hctRes 0 (by simp [hctors])
      have hctor0' : ctors.val[0]'(by simp [hctors]) = ctor := by simp [hctors]
      rw [hctor0'] at hresC
      have hcoC' : L.B.coord occC = some (.ctor η sSort c) := by simpa [c] using hcoC
      obtain ⟨cd, hdeclC, _⟩ := hL.resolveSafe ctor occC hresC
      obtain ⟨rcC', hndC, ty₀, _, hcoC2, htyDen, htyPT, _, hdenCAll, _, _, hctorInfo, _, _⟩ :=
        hL.declSound ctor cd occC hdeclC hresC
      rw [hcoC'] at hcoC2; cases hcoC2
      let perm := dec.ctorPerm (.inl sSort) c
      let srcF := (dec.srcFields (.inl sSort) c){lsFun}
      let HC := Metalean.Checker.Value.ctorHeadSpec L.E η sSort c lsFun perm srcF
      have hdenC : denoteCoord L.E L.B (.ctor η sSort c) lvList = some HC.term := by
        simp [denoteCoord, hdec, hlsFun, HC, perm, srcF]
      have hlvLenC : lvList.length = cd.params.length := by
        obtain ⟨tRep, hdenRep, _⟩ := hdenCAll (List.replicate cd.params.length (Level.zero : Level L.ps.length)) (by simp)
        simpa using denoteCoord_length_unique hdenC hdenRep
      obtain ⟨tC', hdenC', -⟩ := hdenCAll lvList hlvLenC
      rw [hdenC] at hdenC'; cases hdenC'
      have hHC_wf := Layered.Nbe.ctorHeadSpec_wf_of_exchange L.hE (hExch0 c) lsFun
      have hHC_ty : L.E[Γ] ⊢ HC.term.wkClosed : HC.type.wkClosed := HC.term_hasType hHC_wf.1 hHC_wf.2
      have hsargsRepF : List.Forall₂ (RepC W L Γ ρ) sargs sargs' := by
        rw [List.forall₂_iff_get]
        exact ⟨hlenSargs, fun j hj1 _ => hsargsRep j hj1⟩
      have hsargsTyF : ∀ j (hj : j < sargs'.length), ∃ U, L.E[Γ] ⊢ sargs'[j]'hj : U := fun j hj =>
        ⟨_, hps_raw ⟨j, by omega⟩⟩
      have hpiApps : ∀ {k0 : Nat} (Δ₀ : Metalean.Ctx L.ζ L.ps.length 0 k0)
          (ret₀ : Expr L.ζ L.ps.length k0) {f₀ : Expr L.ζ L.ps.length m}
          (xs₀ : Fin k0 → Expr L.ζ L.ps.length m),
          (L.E[Δ₀] ⊢ ok) → (L.E[Δ₀] ⊢ ret₀ typ) →
          (L.E[Γ] ⊢ f₀ : (Δ₀.pi ret₀).wkClosed) → (L.E[Γ] ⊢ xs₀ ⊣ Δ₀) →
          L.E[Γ] ⊢ f₀.apps xs₀ : ret₀.subst xs₀ := by
        intro k0 Δ₀
        induction Δ₀ with
        | nil =>
          intro ret₀ f₀ xs₀ _ _ hf₀ _
          have h1 : xs₀ = Fin.elim0 := funext fun v => v.elim0
          subst h1; simpa [Expr.apps, Expr.subst_closed] using hf₀
        | @snoc m0 Δ₁ t₁ ihΔ =>
          intro ret₀ f₀ xs₀ hOk1 hRet1 hf₀ hxs1
          have hOk0 : L.E[Δ₁] ⊢ ok := by cases hOk1 with | snoc h _ => exact h
          have ⟨_, ht1⟩ : L.E[Δ₁] ⊢ t₁ typ := by cases hOk1 with | snoc _ h => exact h
          have ⟨_, hret1⟩ := hRet1
          have hxs0 : L.E[Γ] ⊢ (fun v : Fin m0 => xs₀ v.castSucc) ⊣ Δ₁ := fun v => by
            have hv := hxs1 v.castSucc
            have hget : Ctx.get v.castSucc (Δ₁.snoc t₁) = (Ctx.get v Δ₁).wk := by
              simp [Ctx.get, Nat.ne_of_lt v.isLt]
            rw [hget] at hv
            have hwk : ((Ctx.get v Δ₁).wk).subst xs₀ = (Ctx.get v Δ₁).subst (fun w => xs₀ w.castSucc) := by
              rw [Expr.wk, Expr.wkFrom, Expr.rename_subst]
              congr 1; funext w; simp [Subst.precomp, Ren.wkFrom, w.isLt]
            rwa [hwk] at hv
          have hf1 := ihΔ (.forallE t₁ ret₀) (fun v => xs₀ v.castSucc) hOk0
            ⟨_, Defeq.forallEDF ht1 hret1 hret1⟩ hf₀ hxs0
          have hlast : L.E[Γ] ⊢ xs₀ (Fin.last m0) : t₁.subst (fun v => xs₀ v.castSucc) := by
            have hv := hxs1 (Fin.last m0)
            have hget : Ctx.get (Fin.last m0) (Δ₁.snoc t₁) = t₁.wk := by simp [Ctx.get]
            rw [hget] at hv
            have hwk : t₁.wk.subst xs₀ = t₁.subst (fun w => xs₀ w.castSucc) := by
              rw [Expr.wk, Expr.wkFrom, Expr.rename_subst]
              congr 1; funext w; simp [Subst.precomp, Ren.wkFrom, w.isLt]
            rwa [hwk] at hv
          have ⟨⟨_, htSub⟩, ⟨_, hretSub⟩⟩ := Defeq.forallE_inv hf1.regular.choose_spec
          have hinstSub : (ret₀.subst (Subst.lift (fun v => xs₀ v.castSucc))).inst (xs₀ (Fin.last m0)) = ret₀.subst xs₀ := by
            rw [Expr.inst, Expr.subst_subst]
            congr 1; funext v
            cases v using Fin.lastCases with
            | last => simp [Subst.comp, Subst.lift_last, Expr.subst_var, Subst.extend_last]
            | cast w => simp only [Subst.comp, Subst.lift_castSucc]; exact Expr.inst_wk _ _
          have hretInst := hretSub.substitution (SubstWF.inst hΓ hlast)
          have happ := Defeq.appDF htSub hretSub hf1 hlast hretInst
          rw [hinstSub] at happ
          simpa [Expr.apps_last] using happ
      have hΓpOk : L.E[(L.E.get η).block.params{lsFun}] ⊢ ok := by
        simpa [Tele.nil_append] using (CtxWF.teleWF hHC_wf.1).of_append.1.appendCtxWF .nil
      have hFdsWF : TeleWF L.E (fun _ => True) ((L.E.get η).block.params{lsFun}) srcF := by
        have h := (CtxWF.teleWF hHC_wf.1).of_append.2
        rw [Tele.nil_append] at h; exact h
      have hFdsPi : L.E[(L.E.get η).block.params{lsFun}] ⊢ srcF.pi HC.ret typ := by
        have hpi : ∀ {x y : Nat} (Δ₀ : Metalean.Ctx L.ζ L.ps.length 0 x)
            (Φ : Metalean.Ctx L.ζ L.ps.length x y) (r : Expr L.ζ L.ps.length y),
            TeleWF L.E (fun _ => True) Δ₀ Φ → (L.E[Δ₀ ++ Φ] ⊢ r typ) → L.E[Δ₀] ⊢ Φ.pi r typ := by
          intro x y Δ₀ Φ
          induction Φ with
          | nil => intro r _ hr; exact hr
          | snoc Φ' t ih =>
            intro r hwf hr
            have ⟨_, _, ht⟩ := hwf.last
            have ⟨_, hr'⟩ := hr
            exact ih (.forallE t r) hwf.init ⟨_, Defeq.forallEDF ht hr' hr'⟩
        exact hpi _ _ HC.ret hFdsWF hHC_wf.2.regular
      have hHC_type_eq : HC.type = ((L.E.get η).block.params{lsFun}).pi (srcF.pi HC.ret) := by
        simp [HC, Metalean.Checker.Value.ctorHeadSpec, Metalean.Checker.Value.HeadSpec.type, Ctx.pi, Tele.foldr_append]
      have hHC_pargs_ty : L.E[Γ] ⊢ applyArgs HC.term.wkClosed sargs' : (srcF.pi HC.ret).subst ps_raw := by
        rw [applyArgs_eq_apps HC.term.wkClosed sargs' hsargsLen]
        exact hpiApps _ _ ps_raw hΓpOk hFdsPi (hHC_type_eq ▸ hHC_ty) hps_wf
      obtain ⟨hT0B, T0', hT0Rep, hT0Ty⟩ :=
        ihCT.2 L hLct Γ ρ occC (.ctor η sSort c) lvList HC.term hΓ hloc hresC hcoC' hlsI hdenC
      have hsargsB : ∀ a ∈ sargs.take params.val, a.Below dep := fun a ha => by
        cases hneuB with | neutral _ h => exact h a (List.mem_of_mem_take ha)
      have hsargsRepTake : List.Forall₂ (RepC W L Γ ρ) (sargs.take params.val) sargs' := by
        rw [htakeEq]; exact hsargsRepF
      obtain ⟨hT1B, T1', hT1Rep, hT1_ty⟩ :=
        ihIM.2 L hLim dep Γ ρ HC.term.wkClosed T0' sargs' hΓ hρ hloc
          (hT0B.mono (Nat.zero_le dep)) hsargsB hT0Rep hsargsRepTake hT0Ty ⟨_, hHC_pargs_ty⟩
      have hT1_eq : L.E[Γ] ⊢ T1' ≡ (srcF.pi HC.ret).subst ps_raw typ :=
        Defeq.uniqTy L.hE hΓ hT1_ty hHC_pargs_ty
      by_cases hlv0 : (L.E.get η).block.level = .zero
      · exact sound_projType_prop hL hLpp hLpf hLw2 hLdom hLguard hΓ hρ hloc hsB hneuB hT1B
          hsRep hs_ind hst_neu'.right hneuBeta hps_raw hps_wf hresI hcoI hdec hlsI hlsFun
          hlenSargs hsargsRep hnpEq hidxLen.2 htakeEq hsargsRepTake rfl hsargsTyF hc_uniq
          hresC hcoC' hdeclC htyDen htyPT hlvLenC hctorInfo
          hT1Rep hT1_eq hlv0 ihPP hdCT hdIM hdPF ihPF hdWhnf2 ihWhnf2 hIsPi ihDom ihGuard hIO_proj
      · exact sound_projType_nonprop hLpf hLw2 hLdom hΓ hρ hloc hsB hT1B hsRep hs_ind
          hps_raw hΓpOk hresI hcoI hdec hc_uniq (hExch0 c) hLevelLe
          hT1Rep hT1_eq hlv0 ihPF ihWhnf2 hIsPi ihDom

end Layered.Nbe.Sound
