module

public import Model.Inductive.FieldExchange

/-!
# Primary and auxiliary `RowFieldExchange` and `blockOf_pubCtor_typeEq`

Provides:
- `ClosedAt` propagation through `Reads`, `ExposeStepT`, `UnannotatesT`, `FieldWalkT`, `bindRaw`,
  and `OpenTerm.close`;
- `publicIhCoreIdx_blockDecor_prim` and `publicIhCoreIdx_blockDecor_aux` (`publicIhCoreIdx` is
  the identity on `blockDecor`);
- `blockOf_aux_rowFieldExchange` (`RowFieldExchange` for auxiliary `(.inr a, c)`);
- `blockOf_primary_rowFieldExchange` (`RowFieldExchange` for primary `(.inl s, c)` via the
  3-phase proof using `clean_extMap_eq_collapse`);
- `blockOf_pubCtor_typeEq` (`ctorHeadSpec.type ≡ primMap (pubCtor s c).ty`).
-/

@[expose] public section

namespace Model

open Metalean Metalean.Checker.Value CategoryTheory Leap.EndStatement
open Layered.Check (famIndTerm famAuxTerm head_map_trans CtxEquivNoRec)
open Leap.SessionTheory (FormerEv EntryEv ExitEv CtorEv PubCtorEv SessionHead
  famAxSigs famAxPrefix famAxHeadOf famAxConst classifyFamAxHead unstepFamAxHead
  axEnvPrefix axEnvPrefix_sigs
  CtxEquiv Ren.toSubst posFields RowFieldExchange teleTake teleAt paramVars closedTele
  sigsPrefix_eq block_map params_map posFields_map)
open Leap.SessionTheory (ctxEquiv_refl typeEq_map_ctx ctxEquiv_get_eq ctxEquiv_toRight ctxEquiv_wf_right)

private theorem tele_le {α : Nat → Type} : ∀ {a b : Nat}, Tele α a b → a ≤ b
  | _, _, .nil => le_rfl
  | _, _, .snoc t _ => Nat.le_succ_of_le (tele_le t)

private theorem ctx_get_append_left {ζ : Sigs} {ℓ a b : Nat}
    (G₁ : Ctx ζ ℓ 0 a) (G₂ : Ctx ζ ℓ a b) (v : Var a) (hle : a ≤ b) :
    (G₁ ++ G₂).get (v.castLE hle) = (G₁.get v).rename (Fin.castLE hle) := by
  induction G₂ with
  | nil => exact (Expr.rename_id _).symm
  | snoc G₂' A ih =>
    have hle' : a ≤ _ := tele_le G₂'
    have h1 : v.castLE hle = (v.castLE hle').castSucc := Fin.ext rfl
    change ((G₁ ++ G₂').snoc A).get (v.castLE hle) = _
    rw [h1, Ctx.get_castSucc, ih hle']
    simp only [Expr.wk, Expr.wkFrom, Expr.rename_rename]
    congr 1; funext u; apply Fin.ext; simp [Ren.comp, Ren.wkFrom, Nat.lt_of_lt_of_le u.isLt hle']

private theorem ctxWF_to_teleWF {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ} {ℓ : Nat} :
    ∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n}, (E[Γ] ⊢[K] ok) → TeleWFR E K (fun _ => True) .nil Γ
  | 0, .nil, _ => .nil
  | _ + 1, .snoc Γ A, h => by
    cases h with | snoc hΓ hA =>
      obtain ⟨u, hA⟩ := hA
      exact .snoc (ctxWF_to_teleWF hΓ) ⟨u, trivial, by simpa [Tele.nil_append] using hA⟩

private theorem teleWFR_mono {ζ : Sigs} {E : Env ζ} {K₁ K₂ : HeadRuleSet ζ} {ℓ a : Nat}
    {P : Level ℓ → Prop} {Γ : Ctx ζ ℓ 0 a} (hK : ∀ {σ} (η : Head ζ σ) r, K₁.allow η r → K₂.allow η r) :
    ∀ {b : Nat} {Δ : Ctx ζ ℓ a b}, TeleWFR E K₁ P Γ Δ → TeleWFR E K₂ P Γ Δ
  | _, .nil, .nil => .nil
  | _, .snoc _ _, .snoc hΔ ⟨u, hPu, hA⟩ => .snoc (teleWFR_mono hK hΔ) ⟨u, hPu, hA.mono hK⟩

/-- Every prefix of a well-formed telescope is well formed. -/
theorem teleWF_teleTake {ζ : Sigs} {E : Env ζ} {ℓ a n : Nat}
    {Γ : Ctx ζ ℓ 0 a} {Δ : Ctx ζ ℓ a (a + n)}
    (hΔ : TeleWF E (fun _ => True) Γ Δ) :
    ∀ (m : Nat) (hm : m ≤ n), TeleWF E (fun _ => True) Γ (teleTake Δ m hm) := by
  have hgo : ∀ (d : Nat) {c : Nat} {Ψ : Ctx ζ ℓ a (c + d)} (hac : a ≤ c),
      TeleWF E (fun _ => True) Γ Ψ → TeleWF E (fun _ => True) Γ (Tele.split hac d Ψ).1 := by
    intro d; induction d with
    | zero => intro _ _ _ h; exact h
    | succ d ihd =>
      intro _ Ψ hac h; cases Ψ with
      | nil => omega
      | snoc Ψ' _ => cases h with | snoc h' _ => exact ihd hac h'
  have hcast : ∀ {n₁ n₂ : Nat} (hn : n₁ = n₂) {Ψ : Ctx ζ ℓ a n₁},
      TeleWF E (fun _ => True) Γ Ψ → TeleWF E (fun _ => True) Γ (Ψ.castEnd hn) := by
    intro _ _ hn _ h; subst hn; exact h
  intro m hm; exact hgo (n - m) (Nat.le_add_right a m) (hcast (by omega) hΔ)

/-- Each entry of a well-formed telescope is typed in its prefix. -/
theorem teleWF_teleAt {ζ : Sigs} {E : Env ζ} {ℓ a n : Nat}
    {Γ : Ctx ζ ℓ 0 a} {Δ : Ctx ζ ℓ a (a + n)}
    (hΔ : TeleWF E (fun _ => True) Γ Δ) (i : Fin n) :
    ∃ uA, E[Γ ++ teleTake Δ i.val i.isLt.le] ⊢ teleAt Δ i : .sort uA := by
  have h1 := teleWF_teleTake hΔ (i.val + 1) i.isLt
  have h2 := teleTake_succ Δ i
  have hgo : ∀ {b : Nat} (Ψ₁ : Ctx ζ ℓ a (b + 1)) (Ψ₂ : Ctx ζ ℓ a b) (A : Expr ζ ℓ b),
      TeleWF E (fun _ => True) Γ Ψ₁ → Ψ₁ = Ψ₂.snoc A →
      ∃ uA, E[Γ ++ Ψ₂] ⊢ A : .sort uA := by
    intro b Ψ₁ Ψ₂ A hΨ hEq
    cases hΨ with
    | nil => exact absurd hEq (by intro h; cases h)
    | snoc _ hty =>
      cases hEq; obtain ⟨uA, _, huA⟩ := hty; exact ⟨uA, huA⟩
  exact hgo _ _ _ h1 h2

private theorem subst_liftN_id {ζ : Sigs} {ℓ a : Nat} :
    ∀ k : Nat, Subst.liftN (Subst.id : Subst ζ ℓ a a) k = Subst.id
  | 0 => rfl
  | k + 1 => by change (Subst.liftN Subst.id k).lift = Subst.id; rw [subst_liftN_id k]; exact Subst.lift_id

private theorem ctx_substN_id {ζ : Sigs} {ℓ : Nat}
    (a k : Nat) (Δ : Ctx ζ ℓ a (a + k)) : Ctx.substN Subst.id k Δ = Δ := by
  induction Δ using Tele.addInduction with
  | nil => rfl
  | snoc k Δ A ih =>
    change (Ctx.substN Subst.id k Δ).snoc (A.subst (Subst.liftN Subst.id k)) = Δ.snoc A
    rw [ih, subst_liftN_id k, Expr.subst_id]

private theorem ctx_pi_rename {ζ : Sigs} {ℓ a b : Nat} (ρ : Ren a b)
    {k : Nat} (Δ : Ctx ζ ℓ a (a + k)) (body : Expr ζ ℓ (a + k)) :
    (Δ.pi body).rename ρ = (Ctx.renameN ρ Δ).pi (body.rename (ρ.liftN k)) := by
  induction Δ using Tele.addInduction with
  | nil => rfl
  | snoc k Δ' A ih =>
    change (Ctx.pi (.forallE A body) Δ').rename ρ =
      Ctx.pi (.forallE (A.rename (ρ.liftN k)) (body.rename (ρ.liftN (k + 1)))) (Ctx.renameN ρ Δ')
    exact ih (.forallE A body)

private theorem ctx_map_renameN {ζ₁ ζ₂ : Sigs} {ℓ a b : Nat} (pre : ζ₁ ⟶ ζ₂) (ρ : Ren a b)
    {k : Nat} (Δ : Ctx ζ₁ ℓ a (a + k)) :
    Ctx.map pre (Ctx.renameN ρ Δ) = Ctx.renameN ρ (Ctx.map pre Δ) := by
  induction Δ using Tele.addInduction with
  | nil => rfl
  | snoc k Δ' A ih =>
    change (Ctx.map pre (Ctx.renameN ρ Δ')).snoc ((A.rename (ρ.liftN k)).map pre) =
      (Ctx.renameN ρ (Ctx.map pre Δ')).snoc ((A.map pre).rename (ρ.liftN k))
    rw [ih, Expr.map_rename]

private theorem expr_instSelf_liftSelf_here {ζ : Sigs} {σ : IndSig} {ℓ n : Nat}
    (e : Expr (ζ.snoc (.inductive σ)) ℓ n) :
    (e.mapHead ((Sigs.Prefix.step Sigs.Prefix.refl).toHeadRen.liftSelf (.inductive σ))).instSelf .here = e := by
  have h := Expr.instSelf_prefix_liftSelf (sig₀ := .inductive σ) (Sigs.Prefix.refl (ζ := ζ.snoc (.inductive σ))) e
  have hid : Expr.map Sigs.Prefix.refl e = e := (Expr.functor ℓ n).map_id_apply (ζ.snoc (.inductive σ)) e
  exact h.trans hid

private theorem sortType_rename {ζ : Sigs} {σ : IndSig} {ℓ m n : Nat}
    (I : Inductive ζ σ) (η : Head ζ (.inductive σ)) (s : σ.SortIdx)
    (ls : Fin σ.nlevels → Level ℓ) (ps : Fin σ.nparams → Expr ζ ℓ m)
    (is : Fin (σ.allNindices s) → Expr ζ ℓ m) (ρ : Ren m n) :
    (I.sortType η s ls ps is).rename ρ =
      I.sortType η s ls (fun q => (ps q).rename ρ) (fun i => (is i).rename ρ) := by
  cases s with
  | inl s' => rfl
  | inr a' =>
    change (Expr.ind _ _ _ (I.auxParams η a' ls ps) _ : Expr ζ ℓ m).rename ρ =
      Expr.ind _ _ _ (I.auxParams η a' ls fun q => (ps q).rename ρ) _
    rw [Expr.rename.ind]
    congr 1
    funext q
    exact Expr.subst_rename _ _ _

private theorem ctx_map_teleTake {ζ₁ ζ₂ : Sigs} {ℓ a n : Nat} (pre : ζ₁ ⟶ ζ₂)
    (Φ : Ctx ζ₁ ℓ a (a + n)) (m : Nat) (hm : m ≤ n) :
    Ctx.map pre (teleTake Φ m hm) = teleTake (Ctx.map pre Φ) m hm := by
  have hsplit : ∀ (d : Nat) {c : Nat} (hac : a ≤ c) (Ψ : Ctx ζ₁ ℓ a (c + d)),
      Ctx.map pre (Tele.split hac d Ψ).1 = (Tele.split hac d (Ctx.map pre Ψ)).1 := by
    intro d; induction d with
    | zero => intro _ _ _; rfl
    | succ d ihd =>
      intro _ hac Ψ; cases Ψ with
      | nil => omega
      | snoc Ψ' A => exact ihd hac Ψ'
  have hcast : ∀ {n₁ n₂ : Nat} (hn : n₁ = n₂) (Ψ : Ctx ζ₁ ℓ a n₁),
      Ctx.map pre (Ψ.castEnd hn) = (Ctx.map pre Ψ).castEnd hn := by
    intro _ _ hn _; subst hn; rfl
  unfold teleTake; rw [hsplit, hcast]

private theorem teleAt_map {ζ₁ ζ₂ : Sigs} {ℓ a n : Nat} (pre : ζ₁ ⟶ ζ₂)
    (Φ : Ctx ζ₁ ℓ a (a + n)) (g : Fin n) :
    (teleAt Φ g).map pre = teleAt (Φ.map pre) g := by
  have h1 := teleTake_succ Φ g
  have h2 := teleTake_succ (Φ.map pre) g
  have h3 := congrArg (Ctx.map pre) h1
  rw [ctx_map_teleTake] at h3
  change teleTake (Φ.map pre) (g.val + 1) _ =
    ((teleTake Φ g.val g.isLt.le).map pre).snoc ((teleAt Φ g).map pre) at h3
  rw [ctx_map_teleTake, h2] at h3
  exact congrArg (fun (Ψ : Ctx ζ₂ ℓ a (a + g.val + 1)) => match Ψ with | .snoc _ A => A) h3.symm

private theorem ctx_get_substN_right {ζ : Sigs} {ℓ m n : Nat}
    (Γ₂ : Ctx ζ ℓ 0 n) (Γ₁ : Ctx ζ ℓ 0 m) (σ : Subst ζ ℓ m n) :
    ∀ {k : Nat} (Δ : Ctx ζ ℓ m (m + k)) (j : Fin k),
      (Γ₂ ++ Ctx.substN σ k Δ).get ⟨n + j.val, by omega⟩ =
        ((Γ₁ ++ Δ).get ⟨m + j.val, by omega⟩).subst (σ.liftN k)
  | 0, .nil, j => j.elim0
  | k + 1, .snoc Δ A, j => by
    cases j using Fin.lastCases with
    | last =>
      have h1 : (⟨n + (Fin.last k).val, by simp⟩ : Var (n + (k + 1))) = Fin.last (n + k) := Fin.ext (by simp)
      have h2 : (⟨m + (Fin.last k).val, by simp⟩ : Var (m + (k + 1))) = Fin.last (m + k) := Fin.ext (by simp)
      rw [h1, h2]
      change ((Γ₂ ++ Ctx.substN σ k Δ).snoc (A.subst (σ.liftN k))).get (Fin.last (n + k)) =
        (((Γ₁ ++ Δ).snoc A).get (Fin.last (m + k))).subst ((σ.liftN k).lift)
      rw [Ctx.get_last, Ctx.get_last, Expr.wk_subst_lift]
    | cast j =>
      have h1 : (⟨n + j.castSucc.val, by omega⟩ : Var (n + (k + 1))) =
          (⟨n + j.val, by omega⟩ : Var (n + k)).castSucc := Fin.ext (by simp)
      have h2 : (⟨m + j.castSucc.val, by omega⟩ : Var (m + (k + 1))) =
          (⟨m + j.val, by omega⟩ : Var (m + k)).castSucc := Fin.ext (by simp)
      rw [h1, h2]
      change ((Γ₂ ++ Ctx.substN σ k Δ).snoc (A.subst (σ.liftN k))).get (⟨n + j.val, by omega⟩ : Var (n + k)).castSucc =
        (((Γ₁ ++ Δ).snoc A).get (⟨m + j.val, by omega⟩ : Var (m + k)).castSucc).subst ((σ.liftN k).lift)
      rw [Ctx.get_castSucc, Ctx.get_castSucc, ctx_get_substN_right Γ₂ Γ₁ σ Δ j, Expr.wk_subst_lift]

private theorem ordBefore_mono_len {ζ₀ : Sigs} {E₀ : Env ζ₀} {ℓ₀ p r : Nat}
    {fe : FormerEv E₀ ℓ₀ (p + r)} {j : Fin (p + r)} (ev : CtorEv fe j) :
    ∀ {m₁ m₂ : Nat}, m₁ ≤ m₂ → (ev.ordBefore m₁).length ≤ (ev.ordBefore m₂).length := by
  intro m₁ m₂ hle
  induction hle with
  | refl => exact le_rfl
  | step h ih =>
    rename_i k
    by_cases hk : k < ev.nf
    · have hs := ev.ordBefore_succ ⟨k, hk⟩
      change (ev.ordBefore (k + 1)).length = (ev.ordBefore k).length + if ev.isRec ⟨k, hk⟩ then 0 else 1 at hs
      simp only [Nat.succ_eq_add_one]; omega
    · have hEq : ev.ordBefore (k + 1) = ev.ordBefore k := by
        unfold CtorEv.ordBefore; congr 1; funext x
        have h1 : x.val < k + 1 ↔ x.val < k := by have := x.isLt; omega
        simp [h1]
      simp only [Nat.succ_eq_add_one, hEq]; exact ih

private theorem collapseSubst_ordField (P : Pred) {ℓ₀ p r : Nat} {fe : FormerEv P.E ℓ₀ (p + r)}
    {j : Fin (p + r)} (ev : CtorEv fe j) :
    ∀ (m : Nat) (hm : m ≤ ev.nf) (g' : Fin ev.nf) (hg' : g'.val < m) (hord : ev.isRec g' = false),
      collapseSubst P ev m hm ⟨fe.np + g'.val, by omega⟩ =
        .var ⟨fe.np + (ev.ordBefore g'.val).length, by
          have hs := ev.ordBefore_succ g'
          have hle := ordBefore_mono_len ev (Nat.succ_le_of_lt hg')
          change (ev.ordBefore (g'.val + 1)).length = (ev.ordBefore g'.val).length + if ev.isRec g' then 0 else 1 at hs
          rw [hord] at hs; simp only [Nat.succ_eq_add_one, Bool.false_eq_true, ↓reduceIte] at hs hle ⊢; omega⟩
  | 0, _, _, hg', _ => absurd hg' (Nat.not_lt_zero _)
  | m + 1, hm, g', hg', hord => by
    have hlt_ord : (ev.ordBefore g'.val).length < (ev.ordBefore (m + 1)).length := by
      have hs := ev.ordBefore_succ g'
      have hle := ordBefore_mono_len ev (Nat.succ_le_of_lt hg')
      change (ev.ordBefore (g'.val + 1)).length = (ev.ordBefore g'.val).length + if ev.isRec g' then 0 else 1 at hs
      rw [hord] at hs; simp only [Nat.succ_eq_add_one, Bool.false_eq_true, ↓reduceIte] at hs hle ⊢; omega
    cases hExit : ev.exit ⟨m, hm⟩ with
    | ordinary O hconv =>
      have hlen : (ev.ordBefore (m + 1)).length = (ev.ordBefore m).length + 1 := by
        have hs := ev.ordBefore_succ ⟨m, hm⟩
        change (ev.ordBefore (m + 1)).length = (ev.ordBefore m).length + if ev.isRec ⟨m, hm⟩ then 0 else 1 at hs
        rw [hs]; simp [CtorEv.isRec, hExit]
      have hfun : collapseSubst P ev (m + 1) hm = fun v =>
          if hv : v.val < fe.np + m then
            (collapseSubst P ev m (Nat.le_of_succ_le hm) ⟨v.val, hv⟩).rename (Fin.castLE (by rw [hlen]; omega))
          else
            .var ⟨fe.np + (ev.ordBefore m).length, by rw [hlen]; omega⟩ := by
        conv_lhs => unfold collapseSubst
        dsimp only; split
        · rfl
        · rename_i hE; rw [hExit] at hE; cases hE
      rw [hfun]
      by_cases hEq : g'.val = m
      · have hnot : ¬ (fe.np + g'.val < fe.np + m) := by omega
        simp only [hnot, ↓reduceDIte]
        exact congrArg Expr.var (Fin.ext (by simp [hEq]))
      · have hlt : fe.np + g'.val < fe.np + m := by omega
        simp only [hlt, ↓reduceDIte]
        rw [collapseSubst_ordField P ev m (Nat.le_of_succ_le hm) g' (by omega) hord]
        rfl
    | recursive arity Δ t κ hΔ hconv =>
      have hne : g'.val ≠ m := by
        intro hEq
        have hrec : ev.isRec g' = true := by
          have hgEq : g' = ⟨m, hm⟩ := Fin.ext hEq
          rw [hgEq]; simp [CtorEv.isRec, hExit]
        rw [hrec] at hord; cases hord
      have hlen : (ev.ordBefore (m + 1)).length = (ev.ordBefore m).length := by
        have hs := ev.ordBefore_succ ⟨m, hm⟩
        change (ev.ordBefore (m + 1)).length = (ev.ordBefore m).length + if ev.isRec ⟨m, hm⟩ then 0 else 1 at hs
        rw [hs]; simp [CtorEv.isRec, hExit]
      have hfun : collapseSubst P ev (m + 1) hm = fun v =>
          if hv : v.val < fe.np + m then
            (collapseSubst P ev m (Nat.le_of_succ_le hm) ⟨v.val, hv⟩).rename (Fin.cast (by rw [hlen]))
          else
            ((Ctx.substN (collapseSubst P ev m (Nat.le_of_succ_le hm)) arity
              (axMapCtx Sigs.Prefix.refl (collapseTerm P fe) Δ)).lam
                (Metalean.Checker.Value.PUnit.unit (punitHead P) fe.level)).rename (Fin.cast (by rw [hlen])) := by
        conv_lhs => unfold collapseSubst
        dsimp only; split
        · rename_i hE; rw [hExit] at hE; cases hE
        · rename_i arity' Δ' _ _ _ _ hE; rw [hExit] at hE; cases hE; rfl
      rw [hfun]
      have hlt : fe.np + g'.val < fe.np + m := by omega
      simp only [hlt, ↓reduceDIte]
      rw [collapseSubst_ordField P ev m (Nat.le_of_succ_le hm) g' (by omega) hord]
      rfl

/-! ### 1. `ClosedAt` propagation from `OpenedCtorT` and `FieldWalkAtT` -/

theorem reads_closedAt {ζ : Sigs} {E : Env ζ} {R : HeadRuleSet ζ}
    {pre : punitEnv.as ⟶ E.as} {ρ : Roles E pre} {ps : List Name} {hnd : ps.Nodup}
    {n m : Nat} {Ξ : LocalContext ζ ps.length n m} {φ : Nat → Option (Var n)}
    {t : Term} {e : Expr ζ ps.length n}
    (hr : Reads E R ρ ps hnd Ξ φ t e) : t.ClosedAt n := by
  induction hr with
  | bound h => exact h
  | free _ | sort _ | const _ _ | natLit _ | strLit _ => trivial
  | app _ _ ihf iha => exact ⟨ihf, iha⟩
  | lam _ _ ihd ihb => exact ⟨ihd, ihb⟩
  | pi _ _ ihd ihb => exact ⟨ihd, ihb⟩
  | letE _ _ _ iht ihv ihb => exact ⟨iht, ihv, ihb⟩
  | proj _ _ _ _ _ _ _ _ _ ihs => exact ihs

theorem term_toOpen_closedAt {d : Nat} {t : Term} (h : t.ClosedAt d) : t.toOpen.ClosedAt d := by
  induction t generalizing d with
  | bound _ => exact h
  | free _ | sort _ | const _ _ | natLit _ | strLit _ => trivial
  | app _ _ ihf iha => exact ⟨ihf h.1, iha h.2⟩
  | lam _ _ iht ihb => exact ⟨iht h.1, ihb h.2⟩
  | pi _ _ iht ihb => exact ⟨iht h.1, ihb h.2⟩
  | letE _ _ _ iht ihv ihb => exact ⟨iht h.1, ihv h.2.1, ihb h.2.2⟩
  | proj _ _ _ ihs => exact ihs h

theorem openTerm_close_closedAt (priv : Nat → Name) {d : Nat} {t : OpenTerm}
    (h : t.ClosedAt d) : (OpenTerm.close priv t).ClosedAt d := by
  induction t generalizing d with
  | bound _ => exact h
  | free _ | sort _ | const _ _ | natLit _ | strLit _ => trivial
  | app _ _ ihf iha => exact ⟨ihf h.1, iha h.2⟩
  | lam _ _ iht ihb => exact ⟨iht h.1, ihb h.2⟩
  | pi _ _ iht ihb => exact ⟨iht h.1, ihb h.2⟩
  | letE _ _ _ iht ihv ihb => exact ⟨iht h.1, ihv h.2.1, ihb h.2.2⟩
  | proj _ _ _ ihs => exact ihs h

theorem openTerm_closedAt_mono {Hd : Type} {d₁ d₂ : Nat} {t : OpenTermH Hd}
    (hle : d₁ ≤ d₂) (h : t.ClosedAt d₁) : t.ClosedAt d₂ := by
  induction t generalizing d₁ d₂ with
  | bound i => exact Nat.lt_of_lt_of_le h hle
  | free _ | sort _ | const _ _ | natLit _ | strLit _ => trivial
  | app _ _ ihf iha => exact ⟨ihf hle h.1, iha hle h.2⟩
  | lam _ _ iht ihb => exact ⟨iht hle h.1, ihb (Nat.succ_le_succ hle) h.2⟩
  | pi _ _ iht ihb => exact ⟨iht hle h.1, ihb (Nat.succ_le_succ hle) h.2⟩
  | letE _ _ _ iht ihv ihb => exact ⟨iht hle h.1, ihv hle h.2.1, ihb (Nat.succ_le_succ hle) h.2.2⟩
  | proj _ _ _ ihs => exact ihs hle h

theorem openTerm_closedAt_mapVars {Hd : Type}
    {fb : Nat → Nat → OpenTermH Hd} {ff : Nat → Nat → OpenTermH Hd}
    {t : OpenTermH Hd} {k d₁ d₂ : Nat}
    (hfb : ∀ s i, i < d₁ + s → (fb (k + s) i).ClosedAt (d₂ + s))
    (hff : ∀ s x, (ff (k + s) x).ClosedAt (d₂ + s))
    (ht : t.ClosedAt d₁) : (t.mapVars fb ff k).ClosedAt d₂ := by
  have hgo : ∀ (t : OpenTermH Hd) (s : Nat),
      t.ClosedAt (d₁ + s) → (t.mapVars fb ff (k + s)).ClosedAt (d₂ + s) := by
    intro t; induction t with
    | bound i => intro s hi; exact hfb s i hi
    | free x => intro s _; exact hff s x
    | sort _ | const _ _ | natLit _ | strLit _ => intro _ _; trivial
    | app _ _ ihf iha => intro s ⟨h1, h2⟩; exact ⟨ihf s h1, iha s h2⟩
    | lam _ _ iht ihb =>
      intro s ⟨h1, h2⟩
      exact ⟨iht s h1, by simpa only [Nat.add_assoc] using ihb (s + 1) (by simpa only [Nat.add_assoc] using h2)⟩
    | pi _ _ iht ihb =>
      intro s ⟨h1, h2⟩
      exact ⟨iht s h1, by simpa only [Nat.add_assoc] using ihb (s + 1) (by simpa only [Nat.add_assoc] using h2)⟩
    | letE _ _ _ iht ihv ihb =>
      intro s ⟨h1, h2, h3⟩
      exact ⟨iht s h1, ihv s h2,
        by simpa only [Nat.add_assoc] using ihb (s + 1) (by simpa only [Nat.add_assoc] using h3)⟩
    | proj _ _ _ ihs => intro s hs; exact ihs s hs
  simpa using hgo t 0 ht

theorem openTerm_closedAt_shift {Hd : Type} {t : OpenTermH Hd} {n d : Nat}
    (ht : t.ClosedAt d) : (t.shift n).ClosedAt (d + n) := by
  unfold OpenTermH.shift
  apply openTerm_closedAt_mapVars (d₁ := d) (d₂ := d + n)
  · intro s i hi; split
    · change i < d + n + s; omega
    · change i + n < d + n + s; omega
  · intro _ _; trivial
  · exact ht

theorem openTerm_closedAt_substOne {Hd : Type} {t v : OpenTermH Hd} {k d : Nat}
    (ht : t.ClosedAt (d + 1)) (hv : v.ClosedAt 0) (hkd : k ≤ d) :
    (t.substOne v k).ClosedAt d := by
  unfold OpenTermH.substOne
  apply openTerm_closedAt_mapVars (d₁ := d + 1) (d₂ := d)
  · intro s i hi; split
    · change i < d + s; omega
    · split
      · exact openTerm_closedAt_mono (by omega) (openTerm_closedAt_shift hv)
      · change i - 1 < d + s; omega
  · intro _ _; trivial
  · exact ht

theorem openTerm_closedAt_apps {Hd : Type} {d : Nat} {f : OpenTermH Hd} {xs : List (OpenTermH Hd)}
    (hf : f.ClosedAt d) (hxs : ∀ x ∈ xs, x.ClosedAt d) : (f.apps xs).ClosedAt d := by
  induction xs generalizing f with
  | nil => exact hf
  | cons x xs ih =>
    exact ih ⟨hf, hxs x List.mem_cons_self⟩ (fun y hy => hxs y (List.mem_cons_of_mem _ hy))

theorem openTerm_closedAt_spine {Hd : Type} {d : Nat} :
    ∀ {t : OpenTermH Hd}, t.ClosedAt d → t.spine.1.ClosedAt d ∧ ∀ a ∈ t.spine.2, a.ClosedAt d
  | .app f a, ⟨hf, ha⟩ => by
    have ⟨h1, h2⟩ := openTerm_closedAt_spine hf
    refine ⟨h1, fun x hx => ?_⟩
    rcases List.mem_append.mp hx with h | h
    · exact h2 x h
    · simp only [List.mem_singleton] at h; subst h; exact ha
  | .bound _, h | .free _, h | .sort _, h | .const _ _, h | .lam _ _, h | .pi _ _, h
  | .letE _ _ _, h | .proj _ _ _, h | .natLit _, h | .strLit _, h =>
    ⟨h, fun _ hx => by cases hx⟩

theorem openTerm_closedAt_substLevels {Hd : Type} {ps : List Name} {us : List ULevel}
    {d : Nat} {t : OpenTermH Hd} (h : t.ClosedAt d) : (t.substLevels ps us).ClosedAt d := by
  induction t generalizing d with
  | bound _ => exact h
  | free _ | sort _ | const _ _ | natLit _ | strLit _ => trivial
  | app _ _ ihf iha => exact ⟨ihf h.1, iha h.2⟩
  | lam _ _ iht ihb => exact ⟨iht h.1, ihb h.2⟩
  | pi _ _ iht ihb => exact ⟨iht h.1, ihb h.2⟩
  | letE _ _ _ iht ihv ihb => exact ⟨iht h.1, ihv h.2.1, ihb h.2.2⟩
  | proj _ _ _ ihs => exact ihs h

theorem openTerm_closedAt_lvlMapEq {Hd : Type} {d : Nat} {t₁ t₂ : OpenTermH Hd}
    (heq : OpenTermH.LvlMapEq t₁ t₂) (ht : t₁.ClosedAt d) : t₂.ClosedAt d := by
  induction heq generalizing d with
  | bound => exact ht
  | free | sort _ | const _ | natLit | strLit => trivial
  | app _ _ ihf iha => exact ⟨ihf ht.1, iha ht.2⟩
  | lam _ _ iht ihb => exact ⟨iht ht.1, ihb ht.2⟩
  | pi _ _ iht ihb => exact ⟨iht ht.1, ihb ht.2⟩
  | letE _ _ _ iht ihv ihb => exact ⟨iht ht.1, ihv ht.2.1, ihb ht.2.2⟩
  | proj _ ihs => exact ihs ht

theorem openTerm_closedAt_abstractOne {Hd : Type} {d : Nat} {x : Nat} {t : OpenTermH Hd}
    (ht : t.ClosedAt d) : (t.abstractOne x).ClosedAt (d + 1) := by
  unfold OpenTermH.abstractOne
  apply openTerm_closedAt_mapVars (d₁ := d) (d₂ := d + 1)
  · intro s i hi; change i < d + 1 + s; omega
  · intro s j; split
    · change 0 + s < d + 1 + s; omega
    · trivial
  · exact ht

theorem openTerm_closedAt_bindRaw {Hd : Type} {lambda : Bool} :
    ∀ {bs : List (OpenBinderH Hd)} {body : OpenTermH Hd},
      (∀ b ∈ bs, b.2.ClosedAt 0) → body.ClosedAt 0 →
      (OpenTermH.bindRaw lambda bs body).ClosedAt 0
  | [], _, _, hbody => hbody
  | p :: bs, body, hbs, hbody => by
    have h1 := hbs p List.mem_cons_self
    have h2 := openTerm_closedAt_bindRaw (lambda := lambda)
      (fun b hb => hbs b (List.mem_cons_of_mem _ hb)) hbody
    cases lambda <;> exact ⟨h1, openTerm_closedAt_abstractOne h2⟩

theorem openTerm_closedAt_exposeStep (P : Pred) {x y : OpenTerm}
    (h : ExposeStepT P.rows x y) (hx : x.ClosedAt 0) : y.ClosedAt 0 := by
  have ⟨hhd, hargs⟩ := openTerm_closedAt_spine hx
  rcases h with ⟨A, b, v, rest, hsp, rfl⟩ | ⟨A, v, b, rest, hsp, rfl⟩ |
    ⟨n, us, rest, r, v, hints, V', hsp, hrmem, _, hrkind, hrU, hrP, _, hlvl, rfl⟩
  · rw [hsp] at hhd hargs
    exact openTerm_closedAt_apps
      (openTerm_closedAt_substOne hhd.2 (hargs v List.mem_cons_self) (Nat.le_refl 0))
      (fun a ha => hargs a (List.mem_cons_of_mem _ ha))
  · rw [hsp] at hhd hargs
    exact openTerm_closedAt_apps (openTerm_closedAt_substOne hhd.2.2 hhd.2.1 (Nat.le_refl 0)) hargs
  · rw [hsp] at hargs
    obtain ⟨_, _, _, _, _, _, _, _, _, hdef, _, _, _, _⟩ := P.denotes.reads r hrmem
    obtain ⟨v₀, hvD, _, _, _⟩ := hdef v hints hrkind hrU hrP
    have hvCl : v.toOpen.ClosedAt 0 := term_toOpen_closedAt (reads_closedAt hvD)
    exact openTerm_closedAt_apps (openTerm_closedAt_lvlMapEq hlvl (openTerm_closedAt_substLevels hvCl)) hargs

theorem openTerm_closedAt_unannotates {unary binary : List Name}
    {x y : OpenTerm} (h : UnannotatesT unary binary x y) (hx : x.ClosedAt 0) : y.ClosedAt 0 := by
  induction h with
  | done _ => exact hx
  | strip hga _ ih =>
    apply ih
    unfold OpenTerm.gadgetArg at hga
    have ⟨_, hargs⟩ := openTerm_closedAt_spine hx
    split at hga <;> try cases hga
    · rename_i hsp; rw [hsp] at hargs
      split at hga <;> cases hga; exact hargs _ List.mem_cons_self
    · rename_i hsp; rw [hsp] at hargs
      split at hga <;> cases hga; exact hargs _ List.mem_cons_self

theorem openTerm_closedAt_fieldWalk (P : Pred) {Avoid Indep : OpenTerm → Prop}
    {unary binary : List Name} {x : OpenTerm} {bs : List OpenBinderT} {z : OpenTerm}
    (hw : FieldWalkT P.rows Avoid Indep unary binary x bs z) :
    x.ClosedAt 0 → (∀ b ∈ bs, b.2.ClosedAt 0) ∧ z.ClosedAt 0 := by
  induction hw with
  | done => intro hx; exact ⟨fun _ h => (by cases h), hx⟩
  | expose hstep _ ih => intro hx; exact ih (openTerm_closedAt_exposeStep P hstep hx)
  | peel hun _ _ _ ih =>
    intro hx
    have ⟨hbs, hz⟩ := ih (openTerm_closedAt_substOne hx.2 trivial (Nat.le_refl 0))
    exact ⟨fun b hb => (List.mem_cons.mp hb).elim (fun h => h ▸ openTerm_closedAt_unannotates hun hx.1) (hbs b), hz⟩

theorem fieldWalk_closedAt (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (j : Fin (memberCountT b syn.registry)) (c : Fin (ctorsOfT syn.outss j.val))
    (g : Fin (syn.fields j c).length) :
    (∀ a ∈ syn.args j c g, a.2.ClosedAt 0) ∧ (syn.tails j c g).ClosedAt 0 := by
  have hOpen := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j c
  have hWalk := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j c g
  have hFCl : ((syn.fields j c)[g]).2.ClosedAt 0 := hOpen.2.2.2.2.2.2.1 _ (List.getElem_mem g.isLt)
  exact openTerm_closedAt_fieldWalk P hWalk.1 hFCl

theorem openTerm_mentions_bindRaw_false {active : List SessionHead} {lambda : Bool} :
    ∀ {bs : List OpenBinderT} {body : OpenTerm},
      (∀ b ∈ bs, OpenTerm.mentions active b.2 = false) →
      OpenTerm.mentions active body = false →
      OpenTerm.mentions active (OpenTermH.bindRaw lambda bs body) = false := by
  have habst : ∀ (t : OpenTerm) (x d : Nat),
      OpenTerm.mentions active t = false →
      OpenTerm.mentions active (t.mapVars (fun _ i => .bound i) (fun d' j => if j = x then .bound d' else .free j) d) = false := by
    intro t; induction t with
    | bound _ | sort _ | const _ _ | natLit _ | strLit _ => intro _ _ h; exact h
    | free _ => intro x d _; simp only [OpenTermH.mapVars]; split <;> rfl
    | app _ _ ih1 ih2 =>
      intro x d h; simp only [OpenTermH.mapVars, OpenTerm.mentions, Bool.or_eq_false_iff] at h ⊢
      exact ⟨ih1 x d h.1, ih2 x d h.2⟩
    | lam _ _ ih1 ih2 | pi _ _ ih1 ih2 =>
      intro x d h; simp only [OpenTermH.mapVars, OpenTerm.mentions, Bool.or_eq_false_iff] at h ⊢
      exact ⟨ih1 x d h.1, ih2 x (d + 1) h.2⟩
    | letE _ _ _ ih1 ih2 ih3 =>
      intro x d h; simp only [OpenTermH.mapVars, OpenTerm.mentions, Bool.or_eq_false_iff] at h ⊢
      exact ⟨⟨ih1 x d h.1.1, ih2 x d h.1.2⟩, ih3 x (d + 1) h.2⟩
    | proj _ _ _ ih =>
      intro x d h; simp only [OpenTermH.mapVars, OpenTerm.mentions, Bool.or_eq_false_iff] at h ⊢
      exact ⟨h.1, ih x d h.2⟩
  intro bs; induction bs with
  | nil => intro body _ hb; exact hb
  | cons p bs ih =>
    intro body hbs hb
    have h1 := hbs p List.mem_cons_self
    have h2 := ih (fun b hmem => hbs b (List.mem_cons_of_mem _ hmem)) hb
    cases lambda
    · change OpenTerm.mentions active (p.2.pi ((OpenTermH.bindRaw false bs body).abstractOne p.1)) = false
      simp only [OpenTerm.mentions, h1, Bool.false_or]
      exact habst _ _ 0 h2
    · change OpenTerm.mentions active (p.2.lam ((OpenTermH.bindRaw true bs body).abstractOne p.1)) = false
      simp only [OpenTerm.mentions, h1, Bool.false_or]
      exact habst _ _ 0 h2

theorem openTerm_freeIn_bindRaw_false {y : Nat} {lambda : Bool} :
    ∀ {bs : List OpenBinderT} {body : OpenTerm},
      (∀ b ∈ bs, b.2.freeIn y = false) → body.freeIn y = false →
      (OpenTermH.bindRaw lambda bs body).freeIn y = false := by
  have habst : ∀ (t : OpenTerm) (x d : Nat),
      t.freeIn y = false →
      (t.mapVars (fun _ i => .bound i) (fun d' j => if j = x then .bound d' else .free j) d).freeIn y = false := by
    intro t; induction t with
    | bound _ | sort _ | const _ _ | natLit _ | strLit _ => intro _ _ h; exact h
    | free z =>
      intro x d h; simp only [OpenTermH.mapVars]; split
      · rfl
      · exact h
    | app _ _ ih1 ih2 =>
      intro x d h; simp only [OpenTermH.mapVars, OpenTermH.freeIn, Bool.or_eq_false_iff] at h ⊢
      exact ⟨ih1 x d h.1, ih2 x d h.2⟩
    | lam _ _ ih1 ih2 | pi _ _ ih1 ih2 =>
      intro x d h; simp only [OpenTermH.mapVars, OpenTermH.freeIn, Bool.or_eq_false_iff] at h ⊢
      exact ⟨ih1 x d h.1, ih2 x (d + 1) h.2⟩
    | letE _ _ _ ih1 ih2 ih3 =>
      intro x d h; simp only [OpenTermH.mapVars, OpenTermH.freeIn, Bool.or_eq_false_iff] at h ⊢
      exact ⟨⟨ih1 x d h.1.1, ih2 x d h.1.2⟩, ih3 x (d + 1) h.2⟩
    | proj _ _ _ ih => intro x d h; exact ih x d h
  intro bs; induction bs with
  | nil => intro body _ hb; exact hb
  | cons p bs ih =>
    intro body hbs hb
    have h1 := hbs p List.mem_cons_self
    have h2 := ih (fun b hmem => hbs b (List.mem_cons_of_mem _ hmem)) hb
    cases lambda
    · change (p.2.pi ((OpenTermH.bindRaw false bs body).abstractOne p.1)).freeIn y = false
      simp only [OpenTermH.freeIn, h1, Bool.false_or]
      exact habst _ _ 0 h2
    · change (p.2.lam ((OpenTermH.bindRaw true bs body).abstractOne p.1)).freeIn y = false
      simp only [OpenTermH.freeIn, h1, Bool.false_or]
      exact habst _ _ 0 h2

theorem openTerm_fieldWalk_avoid_indep {rows₀ : List Row} {Avoid Indep : OpenTerm → Prop}
    {unary binary : List Name} :
    ∀ {x : OpenTerm} {bs : List OpenBinderT} {z : OpenTerm},
      FieldWalkT rows₀ Avoid Indep unary binary x bs z →
      ∀ b ∈ bs, Avoid b.2 ∧ Indep b.2
  | _, _, _, .done, _, h => by cases h
  | _, _, _, .expose _ hrest, b, hb => openTerm_fieldWalk_avoid_indep hrest b hb
  | _, _, _, .peel _ hav hind hrest, b, hb =>
    (List.mem_cons.mp hb).elim (fun h => h ▸ ⟨hav, hind⟩) (openTerm_fieldWalk_avoid_indep hrest b)

theorem openTerm_close_freeOK (priv : Nat → Name) {Q : Nat → Prop} {t : OpenTerm}
    (h : ∀ x, t.freeIn x = true → Q x) : (OpenTerm.close priv t).FreeOK Q := by
  induction t with
  | free x => exact h x (by simp [OpenTermH.freeIn])
  | bound _ | sort _ | const _ _ | natLit _ | strLit _ => trivial
  | app _ _ ihf iha =>
    exact ⟨ihf fun x hx => h x (by simp [OpenTermH.freeIn, hx]),
           iha fun x hx => h x (by simp [OpenTermH.freeIn, hx])⟩
  | lam _ _ ihd ihb =>
    exact ⟨ihd fun x hx => h x (by simp [OpenTermH.freeIn, hx]),
           ihb fun x hx => h x (by simp [OpenTermH.freeIn, hx])⟩
  | pi _ _ ihd ihb =>
    exact ⟨ihd fun x hx => h x (by simp [OpenTermH.freeIn, hx]),
           ihb fun x hx => h x (by simp [OpenTermH.freeIn, hx])⟩
  | letE _ _ _ iht ihv ihb =>
    exact ⟨iht fun x hx => h x (by simp [OpenTermH.freeIn, hx]),
           ihv fun x hx => h x (by simp [OpenTermH.freeIn, hx]),
           ihb fun x hx => h x (by simp [OpenTermH.freeIn, hx])⟩
  | proj _ _ _ ihs => exact ihs h

theorem primary_fieldWalk_avoidsPriv_args_tail (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn) {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length)
    (g : Fin (syn.fields (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).length) :
    let j := Fin.castAdd syn.registry.length s
    let cExp := c.cast (bev.dims_prim_ctors s)
    (∀ a ∈ syn.args j cExp g, a.2.AvoidsPriv bev.priv) ∧
    (syn.tails j cExp g).AvoidsPriv bev.priv := by
  intro j cExp
  have hPnone : ∀ a, P.ρ.coord (bev.priv a) = none := fun a =>
    coord_none_of_not_mem_rows P (bev.priv_fresh a).1
  have hFAv : ((syn.fields j cExp)[g]).2.AvoidsPriv bev.priv :=
    (primary_fields_ret_avoidsPriv P b syn bev hlay s c).1 _ (List.getElem_mem g.isLt)
  have hWalk := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j cExp g
  have hgo : ∀ {Avoid Indep : OpenTerm → Prop} {x : OpenTerm} {bs : List OpenBinderT} {z : OpenTerm},
      FieldWalkT P.rows Avoid Indep syn.unaryGadgets syn.binaryGadgets x bs z →
      x.AvoidsPriv bev.priv → (∀ a ∈ bs, a.2.AvoidsPriv bev.priv) ∧ z.AvoidsPriv bev.priv := by
    intro Avoid Indep x bs z hw
    induction hw with
    | done => intro hx; exact ⟨fun _ h => (by cases h), hx⟩
    | expose hstep _ ih => intro hx; exact ih (avoidsPriv_exposeStep P hPnone hstep hx)
    | peel hun _ _ _ ih =>
      intro hx
      have ⟨hbs, hz⟩ := ih (avoidsPriv_substOne hx.2 trivial)
      exact ⟨fun a ha => (List.mem_cons.mp ha).elim (fun h => h ▸ avoidsPriv_unannotates hun hx.1) (hbs a), hz⟩
  exact hgo hWalk.1 hFAv

/-! ### 2. `publicIhCoreIdx` is the identity on `blockDecor` -/

theorem list_filter_finRange_strictMono (n : Nat) (p : Fin n → Bool) :
    ∀ {i j : Nat} (hi : i < ((List.finRange n).filter p).length)
      (hj : j < ((List.finRange n).filter p).length),
      i < j → (((List.finRange n).filter p)[i]'hi).val < (((List.finRange n).filter p)[j]'hj).val := by
  have hpw : ((List.finRange n).filter p).Pairwise (fun a b : Fin n => a.val < b.val) := by
    apply List.Pairwise.filter
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp [hij]
  intro i j hi hj hij
  exact (List.pairwise_iff_getElem.mp hpw) i j hi hj hij

theorem mergeSort_finRange_id {n : Nat} (key : Fin n → Nat)
    (hmono : ∀ a b : Fin n, a.val < b.val → key a < key b) :
    (List.finRange n).mergeSort (fun f₁ f₂ =>
      key f₁ < key f₂ || (key f₁ == key f₂ && f₁.val ≤ f₂.val)) = List.finRange n := by
  let le : Fin n → Fin n → Bool := fun f₁ f₂ =>
    key f₁ < key f₂ || (key f₁ == key f₂ && f₁.val ≤ f₂.val)
  have hle_iff : ∀ a b : Fin n, le a b = true ↔ a.val ≤ b.val := by
    intro a b
    dsimp only [le]
    by_cases hlt : a.val < b.val
    · have hk := hmono a b hlt
      simp [hk, Nat.le_of_lt hlt]
    · by_cases heq : a.val = b.val
      · have hfeq : a = b := Fin.ext heq; subst hfeq; simp
      · have hgt : b.val < a.val := by omega
        have hk := hmono b a hgt
        have h1 : ¬ (key a < key b) := by omega
        have h3 : ¬ (a.val ≤ b.val) := by omega
        simp [h1, h3]
  have hperm := List.mergeSort_perm (List.finRange n) le
  have hsorted : ((List.finRange n).mergeSort le).Pairwise (fun a b => le a b = true) :=
    List.pairwise_mergeSort (le := le)
      (fun a b c h1 h2 => (hle_iff a c).mpr (Nat.le_trans ((hle_iff a b).mp h1) ((hle_iff b c).mp h2)))
      (fun a b => by
        by_cases h : a.val ≤ b.val
        · exact Bool.or_eq_true_iff.mpr (Or.inl ((hle_iff a b).mpr h))
        · exact Bool.or_eq_true_iff.mpr (Or.inr ((hle_iff b a).mpr (by omega))))
      (List.finRange n)
  have hsorted1 : ((List.finRange n).mergeSort le).Pairwise (fun a b => a.val ≤ b.val) :=
    hsorted.imp fun h => (hle_iff _ _).mp h
  have hsorted2 : (List.finRange n).Pairwise (fun a b => a.val ≤ b.val) := by
    rw [List.pairwise_iff_getElem]; intro i j hi hj hij; simp; omega
  exact List.Perm.eq_of_pairwise (fun a b _ _ h1 h2 => Fin.ext (Nat.le_antisymm h1 h2)) hsorted1 hsorted2 hperm

theorem publicIhCoreIdx_blockDecor_prim (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn) (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length)
    (k : Fin ((blockSig P b syn bev).allCtorNIhs (.inl s) c)) :
    publicIhCoreIdx (blockDecor P b syn bev) (.inl s) c k = k := by
  let ev := bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))
  have hkey : ∀ f : Fin ev.recFields.length,
      (((blockDecor P b syn bev).ctorPerm (.inl s) c).toLean
        ((blockSig P b syn bev).allCtorIhFieldPos (.inl s) c f)).val = ev.recFields[f].val := by
    intro f
    have hge : ¬ (ev.ordFields.length + f.val < ev.ordFields.length) := by omega
    simp [ev, blockDecor, CtorEv.stablePerm, IndSig.allCtorIhFieldPos]
  have hord : publicIhOrder (blockDecor P b syn bev) (.inl s) c =
      List.finRange ((blockSig P b syn bev).allCtorNIhs (.inl s) c) := by
    unfold publicIhOrder
    have hfn : (fun f₁ f₂ : Fin ((blockSig P b syn bev).allCtorNIhs (.inl s) c) =>
        let p₁ := (((blockDecor P b syn bev).ctorPerm (.inl s) c).toLean
          ((blockSig P b syn bev).allCtorIhFieldPos (.inl s) c f₁)).val
        let p₂ := (((blockDecor P b syn bev).ctorPerm (.inl s) c).toLean
          ((blockSig P b syn bev).allCtorIhFieldPos (.inl s) c f₂)).val
        p₁ < p₂ || (p₁ == p₂ && f₁.val ≤ f₂.val)) =
      (fun f₁ f₂ => (ev.recFields[f₁]).val < (ev.recFields[f₂]).val ||
        ((ev.recFields[f₁]).val == (ev.recFields[f₂]).val && f₁.val ≤ f₂.val)) := by
      funext f₁ f₂; simp [hkey]
    rw [hfn]
    exact mergeSort_finRange_id (fun f : Fin ev.recFields.length => (ev.recFields[f]).val)
      (fun f₁ f₂ hlt => list_filter_finRange_strictMono ev.nf ev.isRec f₁.isLt f₂.isLt hlt)
  simp [publicIhCoreIdx, hord]

theorem publicIhCoreIdx_blockDecor_aux (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn) (a : Fin syn.registry.length)
    (c : Fin ((bev.entry a).J.nctors (bev.entry a).sort))
    (k : Fin ((blockSig P b syn bev).allCtorNIhs (.inr a) c)) :
    publicIhCoreIdx (blockDecor P b syn bev) (.inr a) c k = k := by
  let ev := bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))
  have hkey : ∀ f : Fin ev.recFields.length,
      (((blockDecor P b syn bev).ctorPerm (.inr a) c).toLean
        ((blockSig P b syn bev).allCtorIhFieldPos (.inr a) c f)).val = ev.recFields[f].val := by
    intro f
    have hinv := ((bev.entryDecor a).ctorPerm (.inl (bev.entry a).sort) c).left_inv
      ((ev.recFields[f]).cast (bev.dims_aux_nf a c))
    simpa [blockDecor, blockSig, IndSig.allCtorIhFieldPos] using congrArg Fin.val hinv
  have hord : publicIhOrder (blockDecor P b syn bev) (.inr a) c =
      List.finRange ((blockSig P b syn bev).allCtorNIhs (.inr a) c) := by
    unfold publicIhOrder
    have hfn : (fun f₁ f₂ : Fin ((blockSig P b syn bev).allCtorNIhs (.inr a) c) =>
        let p₁ := (((blockDecor P b syn bev).ctorPerm (.inr a) c).toLean
          ((blockSig P b syn bev).allCtorIhFieldPos (.inr a) c f₁)).val
        let p₂ := (((blockDecor P b syn bev).ctorPerm (.inr a) c).toLean
          ((blockSig P b syn bev).allCtorIhFieldPos (.inr a) c f₂)).val
        p₁ < p₂ || (p₁ == p₂ && f₁.val ≤ f₂.val)) =
      (fun f₁ f₂ => (ev.recFields[f₁]).val < (ev.recFields[f₂]).val ||
        ((ev.recFields[f₁]).val == (ev.recFields[f₂]).val && f₁.val ≤ f₂.val)) := by
      funext f₁ f₂; simp [hkey]
    rw [hfn]
    exact mergeSort_finRange_id (fun f : Fin ev.recFields.length => (ev.recFields[f]).val)
      (fun f₁ f₂ hlt => list_filter_finRange_strictMono ev.nf ev.isRec f₁.isLt f₂.isLt hlt)
  simp [publicIhCoreIdx, hord]

/-! ### 3. Auxiliary `RowFieldExchange` (`blockOf_aux_rowFieldExchange`) -/

/-- Target-index identity under `toPubSubst` / `toPosSubst`: substituting `toPubSubst` into
`allTargetIndex` at positional field variables yields `allTargetIndex` at public field variables. -/
theorem allTargetIndex_subst_toPub {ζ : Sigs} {E : Env ζ} {ι : IndSig} {η : Head ζ (.inductive ι)}
    (dec : IndBlockDecor E η) (s : ι.SortIdx) (c : Fin (ι.allNctors s))
    (k : Fin (ι.allNindices s)) :
    let arity := ι.allCtorArity s c
    let p := dec.ctorPerm s c
    let toPubSubst : Subst ζ ι.nlevels (ι.nparams + arity) (ι.nparams + arity) := fun v =>
      if h : v.val < ι.nparams then .var v
      else .var ⟨ι.nparams + (p.toLean ⟨v.val - ι.nparams, by omega⟩).val,
        by have := (p.toLean ⟨v.val - ι.nparams, by omega⟩).isLt; omega⟩
    let psPub : Fin ι.nparams → Expr ζ ι.nlevels (ι.nparams + arity) := fun q => .var ⟨q.val, by omega⟩
    let fdsPub : Fin (ι.allCtorNfields s c) → Expr ζ ι.nlevels (ι.nparams + arity) := fun f =>
      .var ⟨ι.nparams + (p.toLean ⟨f.val, by dsimp [arity, IndSig.allCtorArity]; omega⟩).val,
        by have := (p.toLean ⟨f.val, by dsimp [arity, IndSig.allCtorArity]; omega⟩).isLt; omega⟩
    let psPos : Fin ι.nparams → Expr ζ ι.nlevels (ι.nparams + arity) := fun q => .var ⟨q.val, by omega⟩
    let fdsPos : Fin (ι.allCtorNfields s c) → Expr ζ ι.nlevels (ι.nparams + arity) := fun f =>
      .var ⟨ι.nparams + f.val, by dsimp [arity, IndSig.allCtorArity]; omega⟩
    (E.allTargetIndex η Level.param psPos s c fdsPos k).subst toPubSubst =
      E.allTargetIndex η Level.param psPub s c fdsPub k := by
  cases s with
  | inl s₀ =>
    simp only [Env.allTargetIndex, Ctor.targetIndex_subst]
    congr 1
    · funext q; simp [q.isLt]
    · funext f; simp [show ¬ (ι.nparams + f.val < ι.nparams) by omega]
  | inr a =>
    simp only [Env.allTargetIndex, Ctor.targetIndex_subst, Inductive.auxParams_subst]
    congr 1
    · funext q; simp
    · funext f; simp [show ¬ (ι.nparams + f.val < ι.nparams) by omega]

theorem allTargetIndex_subst_toPos {ζ : Sigs} {E : Env ζ} {ι : IndSig} {η : Head ζ (.inductive ι)}
    (dec : IndBlockDecor E η) (s : ι.SortIdx) (c : Fin (ι.allNctors s))
    (k : Fin (ι.allNindices s)) :
    let arity := ι.allCtorArity s c
    let p := dec.ctorPerm s c
    let toPosSubst : Subst ζ ι.nlevels (ι.nparams + arity) (ι.nparams + arity) := fun v =>
      if h : v.val < ι.nparams then .var v
      else .var ⟨ι.nparams + (p.toMeta ⟨v.val - ι.nparams, by omega⟩).val,
        by have := (p.toMeta ⟨v.val - ι.nparams, by omega⟩).isLt; omega⟩
    let psPub : Fin ι.nparams → Expr ζ ι.nlevels (ι.nparams + arity) := fun q => .var ⟨q.val, by omega⟩
    let fdsPub : Fin (ι.allCtorNfields s c) → Expr ζ ι.nlevels (ι.nparams + arity) := fun f =>
      .var ⟨ι.nparams + (p.toLean ⟨f.val, by dsimp [arity, IndSig.allCtorArity]; omega⟩).val,
        by have := (p.toLean ⟨f.val, by dsimp [arity, IndSig.allCtorArity]; omega⟩).isLt; omega⟩
    let psPos : Fin ι.nparams → Expr ζ ι.nlevels (ι.nparams + arity) := fun q => .var ⟨q.val, by omega⟩
    let fdsPos : Fin (ι.allCtorNfields s c) → Expr ζ ι.nlevels (ι.nparams + arity) := fun f =>
      .var ⟨ι.nparams + f.val, by dsimp [arity, IndSig.allCtorArity]; omega⟩
    (E.allTargetIndex η Level.param psPub s c fdsPub k).subst toPosSubst =
      E.allTargetIndex η Level.param psPos s c fdsPos k := by
  intro arity p toPosSubst psPub fdsPub psPos fdsPos
  have hfp : ∀ f : Fin (ι.allCtorNfields s c),
      (fdsPub f).subst toPosSubst = fdsPos f := by
    intro f
    let f' : Fin arity := ⟨f.val, by dsimp [arity, IndSig.allCtorArity]; omega⟩
    have hnot : ¬ (ι.nparams + (p.toLean f').val < ι.nparams) := Nat.not_lt.2 (Nat.le_add_right _ _)
    change Expr.subst toPosSubst (.var _) = _
    rw [Expr.subst_var]
    exact (dite_eq_right hnot).trans (congrArg Expr.var (Fin.ext (congrArg (ι.nparams + ·) (congrArg Fin.val
      ((congrArg p.toMeta (Fin.ext (Nat.add_sub_cancel_left _ _))).trans (p.right_inv f'))))))
  cases s with
  | inl s₀ =>
    simp only [Env.allTargetIndex, Ctor.targetIndex_subst]
    congr 1
    · funext q; simp [psPub, psPos, toPosSubst, q.isLt]
    · funext f; exact hfp f
  | inr a =>
    simp only [Env.allTargetIndex, Ctor.targetIndex_subst, Inductive.auxParams_subst]
    congr 1
    · funext q; simp [psPub, psPos, toPosSubst]
    · funext f; exact hfp (f.cast (((E.get η).block.auxSorts a).ctorArity_eq c).1)

/-- Lift a substitution through `Subst.liftN` of `auxParams` in `E₁`. -/
private theorem subst_liftN_auxParams_comm {ζ : Sigs} {ℓ a b arity : Nat}
    (auxP : Fin b → Expr ζ ℓ a) (f : Fin arity → Fin arity) :
    let sub1 : Subst ζ ℓ (b + arity) (b + arity) := fun w =>
      if h : w.val < b then .var w
      else .var ⟨b + (f ⟨w.val - b, by omega⟩).val, by have := (f ⟨w.val - b, by omega⟩).isLt; omega⟩
    let sub2 : Subst ζ ℓ (a + arity) (a + arity) := fun w =>
      if h : w.val < a then .var w
      else .var ⟨a + (f ⟨w.val - a, by omega⟩).val, by have := (f ⟨w.val - a, by omega⟩).isLt; omega⟩
    ∀ w : Var (b + arity),
      (sub1 w).subst (Subst.liftN auxP arity) =
        (Subst.liftN auxP arity w).subst sub2 := by
  intro sub1 sub2 w
  by_cases hw : w.val < b
  · have hs1 : sub1 w = .var w := dite_eq_left hw
    have hw1 : w = (⟨w.val, hw⟩ : Fin b).castAdd arity := Fin.ext rfl
    have hid : Subst.precomp sub2 (Ren.wkN arity) = fun u => .var (Ren.wkN arity u) :=
      funext fun u => dite_eq_left (show (Fin.castAdd arity u).val < a from u.isLt)
    rw [hs1, Expr.subst_var, hw1, Subst.liftN_castAdd, Expr.wkN_eq_rename, Expr.rename_subst, hid,
      Expr.subst_vars]
  · have hwLt : w.val - b < arity := by omega
    have hs1 : sub1 w = .var (Fin.natAdd b (f ⟨w.val - b, hwLt⟩)) := dite_eq_right hw
    have hw1 : w = Fin.natAdd b ⟨w.val - b, hwLt⟩ := Fin.ext (by simp only [Fin.val_natAdd]; omega)
    have hnot : ¬ (Fin.natAdd a (⟨w.val - b, hwLt⟩ : Fin arity)).val < a :=
      Nat.not_lt.2 (Nat.le_add_right _ _)
    have hs2 : sub2 (Fin.natAdd a ⟨w.val - b, hwLt⟩) = .var (Fin.natAdd a (f ⟨w.val - b, hwLt⟩)) :=
      (dite_eq_right hnot).trans (congrArg Expr.var (Fin.ext
        (congrArg (fun j => a + (f j).val) (Fin.ext (Nat.add_sub_cancel_left _ _)))))
    rw [hs1, Expr.subst_var, Subst.liftN_var]
    conv_rhs => rw [hw1, Subst.liftN_var, Expr.subst_var, hs2]

/-- Substituting a field permutation after its inverse is the identity. -/
private theorem permSubst_inv {ζ : Sigs} {ℓ n k : Nat} (g h : Fin k → Fin k)
    (hgh : ∀ j, h (g j) = j) (v : Var (n + k)) :
    Expr.subst (fun w : Var (n + k) => if hw : w.val < n then (Expr.var w : Expr ζ ℓ (n + k))
        else .var ⟨n + (h ⟨w.val - n, by omega⟩).val, by have := (h ⟨w.val - n, by omega⟩).isLt; omega⟩)
      ((fun w : Var (n + k) => if hw : w.val < n then (Expr.var w : Expr ζ ℓ (n + k))
        else .var ⟨n + (g ⟨w.val - n, by omega⟩).val, by have := (g ⟨w.val - n, by omega⟩).isLt; omega⟩) v) =
      .var v := by
  by_cases hv : v.val < n
  · simp only [hv, ↓reduceDIte, Expr.subst_var]
  · have hnot : ¬ (n + (g ⟨v.val - n, by omega⟩).val < n) := Nat.not_lt.2 (Nat.le_add_right _ _)
    simp only [hv, hnot, ↓reduceDIte, Expr.subst_var, Nat.add_sub_cancel_left, Fin.eta, hgh]
    exact congrArg Expr.var (Fin.ext (by simp only; omega))

/-- The container's `RowFieldExchange` for auxiliary entry `a`, read off `P.denotes.reads`. -/
private theorem aux_container_rowFieldExchange (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn) {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (a : Fin syn.registry.length) (c : Fin ((bev.entry a).J.nctors (bev.entry a).sort)) :
    RowFieldExchange P.E (bev.entry a).η (bev.entryDecor a) (.inl (bev.entry a).sort) c := by
  obtain ⟨rC, hrCmem, hrCnm, _, _, _, _, _, _, _, _, _, hrCkind, _⟩ :=
    hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a
  obtain ⟨_, _, _, _, hrco, _, _, _, _, _, hrf, _, _, _⟩ := P.denotes.reads rC hrCmem
  obtain ⟨ιC, ηC, sC, decC, hrcEq, hdecC, _, _, _, _, _, hrfeC, _, _⟩ :=
    hrf _ _ _ _ _ _ _ _ _ hrCkind
  have hcoE := (bev.reads.2.2.2.2.2.1 a).1
  rw [← hrCnm, hrco] at hcoE
  rw [hrcEq] at hcoE; cases hcoE
  have hdecEq : decC = bev.entryDecor a := by
    have h1 := bev.entryDecor_eq a; rw [hdecC] at h1; cases h1; rfl
  subst hdecEq
  exact hrfeC c

/-- The auxiliary sort's positional fields are the container's, lifted along `stepSig`, `e.us`,
and `auxParams`. -/
private theorem aux_posFields_eq (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn) (a : Fin syn.registry.length)
    (c : Fin ((bev.entry a).J.nctors (bev.entry a).sort)) :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let stepSig : P.ζ ⟶ P.ζ.snoc (.inductive (blockSig P b syn bev)) := .step .refl
    let e := bev.entry a
    let arity := e.J.allCtorArity (.inl e.sort) c
    posFields E₁ .here (.inr a) c =
      Ctx.substN (auxParams P b syn bev a) arity
        (((posFields P.E e.η (.inl e.sort) c).map stepSig){e.us}) := by
  intro I E₁ stepSig e arity
  unfold posFields
  rw [aux_allFieldTele_eq_substN_posFields P b syn bev a c]
  have hcastInv : ∀ {n₁ n₂ : Nat} (h : n₁ = n₂)
      (G : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length bev.fe.np n₁),
      (G.castEnd h).castEnd h.symm = G := by intro _ _ h _; subst h; rfl
  rw [hcastInv, Ctx.map_instL]; rfl

/-- `auxParams a` is a well-formed substitution from the lifted container parameters. -/
private theorem aux_auxParams_substWF (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn) (a : Fin syn.registry.length) :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let stepSig : P.ζ ⟶ P.ζ.snoc (.inductive (blockSig P b syn bev)) := .step .refl
    let e := bev.entry a
    E₁[I.params.map stepSig] ⊢ auxParams P b syn bev a ⊣
      ((P.E.get e.η).block.params.map stepSig){e.us} := by
  intro I E₁ stepSig e
  have hdSub := entryEv_d_substWF P b syn bev a
  let prePubEnv := axEnvPrefix P.E (fun s : Fin b.types.length => bev.fe.A (Fin.castAdd syn.registry.length s))
    b.types.length (Nat.le_refl _)
  have hpsPub : (bev.fe.pubEnv.get (e.η.map (famAxPrefix P.ζ syn.universes.length b.types.length))).block.params =
      (P.E.get e.η).block.params.map (famAxPrefix P.ζ syn.universes.length b.types.length) := by
    have h := params_map prePubEnv e.η
    rwa [axEnvPrefix_sigs] at h
  intro q
  have hq := (primMap_defeq P b syn bev (hdSub q)).mono (K₂ := .all) (fun _ _ _ => trivial)
  rw [hpsPub] at hq
  have hctx : primMapCtx P b syn bev (bev.fe.paramsUp b.types.length) = I.params.map stepSig := by
    simp only [primMapCtx, FormerEv.paramsUp, I, blockOf]
    exact axMapCtx_of_prefix stepSig (primTerm P b syn bev) bev.fe.params
  have hty : primMap P b syn bev (((((P.E.get e.η).block.params.map (famAxPrefix P.ζ syn.universes.length b.types.length)){e.us}).get q).subst e.d) =
      ((((P.E.get e.η).block.params.map stepSig){e.us}).get q).subst (auxParams P b syn bev a) := by
    rw [primMap, ← axMap_subst]
    congr 1
    rw [← Ctx.map_instL, Ctx.get_map, axMap_of_prefix, ← Ctx.get_map, Ctx.map_instL]
  rw [hctx, hty] at hq
  exact hq

/-- The container's public and positional field telescopes, lifted along `stepSig` and `e.us`, are
well-formed over the lifted container parameters. -/
private theorem aux_container_fieldsWF (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn) {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (a : Fin syn.registry.length) (c : Fin ((bev.entry a).J.nctors (bev.entry a).sort)) :
    let E₁ := P.E.snoc (.inductive (blockOf P b syn bev))
    let stepSig : P.ζ ⟶ P.ζ.snoc (.inductive (blockSig P b syn bev)) := .step .refl
    let e := bev.entry a
    TeleWF E₁ (fun _ => True) (((P.E.get e.η).block.params.map stepSig){e.us})
        ((((bev.entryDecor a).srcFields (.inl e.sort) c).map stepSig){e.us}) ∧
      TeleWF E₁ (fun _ => True) (((P.E.get e.η).block.params.map stepSig){e.us})
        (((posFields P.E e.η (.inl e.sort) c).map stepSig){e.us}) := by
  intro E₁ stepSig e
  have hrfe := aux_container_rowFieldExchange P b syn bev hlay a c
  let preStep : P.E.as ⟶ E₁.as := Env.Prefix.step .refl
  have hK : HeadRuleSet.MapsTo stepSig (.all : HeadRuleSet P.ζ) .all :=
    HeadRuleSet.MapsTo.all_right _ _
  have hps : preStep.sigs = stepSig := rfl
  have h1 := (hrfe.1.map preStep hK).instLevel e.us
  have h2 := (hrfe.2.1.map preStep hK).instLevel e.us
  rw [hps, Ctx.map_append, Ctx.instL_append] at h1 h2
  exact ⟨(teleWF_append_inv0 (ctxWF_to_teleWF h1)).2, (teleWF_append_inv0 (ctxWF_to_teleWF h2)).2⟩

/-- `toPubSubst` of the auxiliary sort is well-formed, from the container's `toPubSubst`. -/
private theorem aux_toPubWF (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn) {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (a : Fin syn.registry.length) (c : Fin ((bev.entry a).J.nctors (bev.entry a).sort)) :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let stepSig : P.ζ ⟶ P.ζ.snoc (.inductive (blockSig P b syn bev)) := .step .refl
    let dec := blockDecor P b syn bev
    let e := bev.entry a
    let arity := e.J.allCtorArity (.inl e.sort) c
    let toPubI : Subst (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length
        ((blockSig P b syn bev).nparams + (blockSig P b syn bev).allCtorArity (.inr a) c)
        ((blockSig P b syn bev).nparams + (blockSig P b syn bev).allCtorArity (.inr a) c) := fun w =>
      if h : w.val < (blockSig P b syn bev).nparams then .var w
      else .var ⟨(blockSig P b syn bev).nparams + ((dec.ctorPerm (.inr a) c).toLean ⟨w.val - (blockSig P b syn bev).nparams, by omega⟩).val,
        by have := ((dec.ctorPerm (.inr a) c).toLean ⟨w.val - (blockSig P b syn bev).nparams, by omega⟩).isLt; omega⟩
    (E₁[I.params.map stepSig ++ dec.srcFields (.inr a) c] ⊢
      Subst.liftN (auxParams P b syn bev a) arity ⊣
      ((P.E.get e.η).block.params.map stepSig){e.us} ++
        ((((bev.entryDecor a).srcFields (.inl e.sort) c).map stepSig){e.us})) →
    (E₁[(E₁.get .here).block.params ++ dec.srcFields (.inr a) c] ⊢ ok) →
    E₁[(E₁.get .here).block.params ++ dec.srcFields (.inr a) c] ⊢
      toPubI ⊣ (E₁.get .here).block.params ++ posFields E₁ .here (.inr a) c := by
  intro I E₁ stepSig dec e arity toPubI hSubPub hPubCtxWF
  have hrfe := aux_container_rowFieldExchange P b syn bev hlay a c
  let preStep : P.E.as ⟶ E₁.as := Env.Prefix.step .refl
  let perm := (bev.entryDecor a).ctorPerm (.inl e.sort) c
  have hK : HeadRuleSet.MapsTo stepSig (.all : HeadRuleSet P.ζ) .all :=
    HeadRuleSet.MapsTo.all_right _ _
  have hParamsEq : (E₁.get .here).block.params = I.params.map stepSig := by
    change (I.map stepSig).params = I.params.map stepSig; rfl
  have hPosEq : posFields E₁ .here (.inr a) c =
      Ctx.substN (auxParams P b syn bev a) arity
        (((posFields P.E e.η (.inl e.sort) c).map stepSig){e.us}) :=
    aux_posFields_eq P b syn bev a c
  let toPubC : Subst (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length
    (e.J.nparams + arity) (e.J.nparams + arity) := fun w =>
  if h : w.val < e.J.nparams then .var w
  else .var ⟨e.J.nparams + (perm.toLean ⟨w.val - e.J.nparams, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) w.isLt⟩).val,
    Nat.add_lt_add_left (perm.toLean _).isLt e.J.nparams⟩
  rw [hParamsEq]
  have hToPubC_m : E₁[((P.E.get e.η).block.params.map stepSig){e.us} ++
      ((((bev.entryDecor a).srcFields (.inl e.sort) c).map stepSig){e.us})] ⊢ toPubC ⊣
      ((P.E.get e.η).block.params.map stepSig){e.us} ++
        (((posFields P.E e.η (.inl e.sort) c).map stepSig){e.us}) := by
    intro w
    have h1 := ((hrfe.2.2.1 w).map preStep hK).instLevel e.us
    have hps : preStep.sigs = stepSig := rfl
    rw [hps, Ctx.map_append, Ctx.instL_append, Expr.map_subst, Expr.instL_subst] at h1
    have hfn : InstLevel.inst e.us (Subst.map stepSig (fun v : Var (e.J.nparams + arity) =>
        if h : v.val < e.J.nparams then (Expr.var v : Expr P.ζ e.J.nlevels (e.J.nparams + arity))
        else Expr.var ⟨e.J.nparams + (perm.toLean ⟨v.val - e.J.nparams, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) v.isLt⟩).val,
          Nat.add_lt_add_left (perm.toLean _).isLt e.J.nparams⟩)) = toPubC := by
      funext v; dsimp only [InstLevel.inst, Subst.map, toPubC]; split <;> rfl
    have hvar : InstLevel.inst e.us (Expr.map stepSig (if h : w.val < e.J.nparams then
        (Expr.var w : Expr P.ζ e.J.nlevels (e.J.nparams + arity))
        else Expr.var ⟨e.J.nparams + (perm.toLean ⟨w.val - e.J.nparams, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) w.isLt⟩).val,
          Nat.add_lt_add_left (perm.toLean _).isLt e.J.nparams⟩)) = toPubC w := by
      dsimp only [toPubC]; split <;> rfl
    have hget : InstLevel.inst e.us (Expr.map stepSig (Ctx.get w ((P.E.get e.η).block.params ++ posFields P.E e.η (.inl e.sort) c))) =
        Ctx.get w (((P.E.get e.η).block.params.map stepSig){e.us} ++ ((posFields P.E e.η (.inl e.sort) c).map stepSig){e.us}) := by
      rw [← Ctx.get_map, Ctx.get_instL, Ctx.map_append, Ctx.instL_append]
    rw [hfn, hvar, hget] at h1; exact h1
  intro v
  by_cases hv : v.val < bev.fe.np
  · simp only [toPubI, hv, ↓reduceDIte]
    have hgetL : (I.params.map stepSig ++ posFields E₁ .here (.inr a) c).get v =
        ((I.params.map stepSig).get ⟨v.val, hv⟩).rename (Fin.castLE (Nat.le_add_right _ _)) := by
      have hv1 : v = (⟨v.val, hv⟩ : Var bev.fe.np).castLE (Nat.le_add_right _ _) := Fin.ext rfl
      conv_lhs => rw [hv1]
      exact ctx_get_append_left _ _ _ _
    have hgetR : (I.params.map stepSig ++ dec.srcFields (.inr a) c).get v =
        ((I.params.map stepSig).get ⟨v.val, hv⟩).rename (Fin.castLE (Nat.le_add_right _ _)) := by
      have hv1 : v = (⟨v.val, hv⟩ : Var bev.fe.np).castLE (Nat.le_add_right _ _) := Fin.ext rfl
      conv_lhs => rw [hv1]
      exact ctx_get_append_left _ _ _ _
    have hrenSub : (((I.params.map stepSig).get ⟨v.val, hv⟩).rename (Fin.castLE (Nat.le_add_right _ _))).subst toPubI =
        ((I.params.map stepSig).get ⟨v.val, hv⟩).rename (Fin.castLE (Nat.le_add_right _ _)) := by
      rw [Expr.rename_subst, ← Expr.subst_vars]
      congr 1; funext u; simp [Subst.precomp, toPubI, u.isLt]
    rw [hgetL, hrenSub, ← hgetR]
    exact (hParamsEq ▸ hPubCtxWF).var v
  · have hfLt : v.val - bev.fe.np < arity := by
      have := v.isLt; change v.val < bev.fe.np + arity at this; omega
    let w₀ : Var (e.J.nparams + arity) := ⟨e.J.nparams + (v.val - bev.fe.np), by omega⟩
    have h1 := (hToPubC_m w₀).substitution hSubPub
    have hsubL : (toPubC w₀).subst (Subst.liftN (auxParams P b syn bev a) arity) = toPubI v := by
      rw [subst_liftN_auxParams_comm (auxParams P b syn bev a) perm.toLean w₀]
      have hw1 : w₀ = Fin.natAdd e.J.nparams ⟨v.val - bev.fe.np, hfLt⟩ := Fin.ext rfl
      rw [hw1, Subst.liftN_var, Expr.subst_var]
      have hnot : ¬ (Fin.natAdd bev.fe.np (⟨v.val - bev.fe.np, hfLt⟩ : Fin arity)).val < bev.fe.np :=
        Nat.not_lt.2 (Nat.le_add_right _ _)
      refine (dite_eq_right hnot).trans (Eq.trans ?_ (dite_eq_right hv : toPubI v = _).symm)
      exact congrArg Expr.var (Fin.ext (congrArg (bev.fe.np + ·)
        (congrArg (fun j => (perm.toLean j).val) (Fin.ext (Nat.add_sub_cancel_left _ _)))))
    have hsubR : (((((P.E.get e.η).block.params.map stepSig){e.us} ++
        ((posFields P.E e.η (.inl e.sort) c).map stepSig){e.us}).get w₀).subst toPubC).subst
        (Subst.liftN (auxParams P b syn bev a) arity) =
        ((I.params.map stepSig ++ posFields E₁ .here (.inr a) c).get v).subst toPubI := by
      rw [Expr.subst_subst]
      have hvEq : v = ⟨bev.fe.np + (v.val - bev.fe.np), by omega⟩ := Fin.ext (by simp; omega)
      conv_rhs => rw [hvEq, hPosEq]
      rw [ctx_get_substN_right (I.params.map stepSig) _ (auxParams P b syn bev a) _ ⟨v.val - bev.fe.np, hfLt⟩,
        Expr.subst_subst]
      congr 1; funext u
      exact subst_liftN_auxParams_comm (auxParams P b syn bev a) perm.toLean u
    rw [hsubL, hsubR] at h1; exact h1

/-- `toPosSubst` of the auxiliary sort is well-formed, from `aux_field_exchange_noRec`. -/
private theorem aux_toPosWF (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn) {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (a : Fin syn.registry.length) (c : Fin ((bev.entry a).J.nctors (bev.entry a).sort)) :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let dec := blockDecor P b syn bev
    let toPosI : Subst (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length
        ((blockSig P b syn bev).nparams + (blockSig P b syn bev).allCtorArity (.inr a) c)
        ((blockSig P b syn bev).nparams + (blockSig P b syn bev).allCtorArity (.inr a) c) := fun w =>
      if h : w.val < (blockSig P b syn bev).nparams then .var w
      else .var ⟨(blockSig P b syn bev).nparams + ((dec.ctorPerm (.inr a) c).toMeta ⟨w.val - (blockSig P b syn bev).nparams, by omega⟩).val,
        by have := ((dec.ctorPerm (.inr a) c).toMeta ⟨w.val - (blockSig P b syn bev).nparams, by omega⟩).isLt; omega⟩
    E₁[(E₁.get .here).block.params ++ posFields E₁ .here (.inr a) c] ⊢
      toPosI ⊣ (E₁.get .here).block.params ++ dec.srcFields (.inr a) c := by
  intro I E₁ dec toPosI
  let stepSig : P.ζ ⟶ P.ζ.snoc (.inductive (blockSig P b syn bev)) := .step .refl
  let e := bev.entry a
  let arity := e.J.allCtorArity (.inl e.sort) c
  let perm := (bev.entryDecor a).ctorPerm (.inl e.sort) c
  have hParamsEq : (E₁.get .here).block.params = I.params.map stepSig := by
    change (I.map stepSig).params = I.params.map stepSig; rfl
  have ⟨hEx, _⟩ := aux_field_exchange_noRec P b syn bev hlay a c
  have h1 : E₁[I.params.map stepSig ++ E₁.allFieldTele .here Level.param .var (.inr a) c] ⊢
      Ren.toSubst (auxToPosRen (Nat.le_refl arity) (Nat.add_assoc _ _ _).symm perm) ⊣
      I.params.map stepSig ++ dec.srcFields (.inr a) c :=
    fun w => (hEx w).mono (K₂ := .all) (fun _ _ _ => trivial)
  rw [hParamsEq]
  have hcastSub : ∀ {n₁ n₂ : Nat} (hn : n₁ = n₂)
      (G : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length 0 n₁)
      (σ : Subst (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length (bev.fe.np + arity) n₁),
      (E₁[G] ⊢ σ ⊣ I.params.map stepSig ++ dec.srcFields (.inr a) c) →
      E₁[G.castEnd hn] ⊢ (fun w => (σ w).rename (Fin.cast hn)) ⊣ I.params.map stepSig ++ dec.srcFields (.inr a) c := by
    intro n₁ _ hn _ _ h; subst hn
    have hfid : ∀ x : Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length n₁,
        x.rename (Fin.cast (rfl : n₁ = n₁)) = x := fun x => Expr.rename_id x
    simpa only [Tele.castEnd, cast_eq, hfid] using h
  have hG : (I.params.map stepSig ++ E₁.allFieldTele .here Level.param .var (.inr a) c).castEnd (Nat.add_assoc _ _ _) =
      I.params.map stepSig ++ posFields E₁ .here (.inr a) c := by
    unfold posFields
    have hcastApp : ∀ {n₁ n₂ : Nat} (hn : n₁ = n₂)
        (G₁ : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length 0 bev.fe.np)
        (G₂ : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length bev.fe.np n₁),
        (G₁ ++ G₂).castEnd hn = G₁ ++ G₂.castEnd hn := by intro _ _ hn _ _; subst hn; rfl
    exact hcastApp _ _ _
  have h2 := hcastSub (Nat.add_assoc _ _ _) _ _ h1
  rw [hG] at h2
  have hfn : (fun w : Var (bev.fe.np + arity) =>
      (Ren.toSubst (auxToPosRen (Nat.le_refl arity) (Nat.add_assoc _ _ _).symm perm) w).rename
        (Fin.cast (Nat.add_assoc _ _ _))) = toPosI := by
    funext w
    dsimp only [Ren.toSubst, auxToPosRen, Perm.invRen, toPosI]
    by_cases hw : w.val < bev.fe.np
    · simp [hw]
    · simp [hw]; rfl
  rwa [hfn] at h2

/-- Positional-to-public entry `TypeEq` of the auxiliary sort, from `aux_field_exchange_noRec`. -/
private theorem aux_entry_rev (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn) {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (a : Fin syn.registry.length) (c : Fin ((bev.entry a).J.nctors (bev.entry a).sort)) :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let dec := blockDecor P b syn bev
    let toPosI : Subst (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length
        ((blockSig P b syn bev).nparams + (blockSig P b syn bev).allCtorArity (.inr a) c)
        ((blockSig P b syn bev).nparams + (blockSig P b syn bev).allCtorArity (.inr a) c) := fun w =>
      if h : w.val < (blockSig P b syn bev).nparams then .var w
      else .var ⟨(blockSig P b syn bev).nparams + ((dec.ctorPerm (.inr a) c).toMeta ⟨w.val - (blockSig P b syn bev).nparams, by omega⟩).val,
        by have := ((dec.ctorPerm (.inr a) c).toMeta ⟨w.val - (blockSig P b syn bev).nparams, by omega⟩).isLt; omega⟩
    ∀ f : Fin ((blockSig P b syn bev).allCtorArity (.inr a) c),
      TypeEqR E₁ .all ((E₁.get .here).block.params ++ posFields E₁ .here (.inr a) c)
        (((E₁.get .here).block.params ++ posFields E₁ .here (.inr a) c).get
          ⟨(blockSig P b syn bev).nparams + f.val, by have := f.isLt; omega⟩)
        ((((E₁.get .here).block.params ++ dec.srcFields (.inr a) c).get
          ⟨(blockSig P b syn bev).nparams + ((dec.ctorPerm (.inr a) c).toLean f).val, by have := ((dec.ctorPerm (.inr a) c).toLean f).isLt; omega⟩).subst toPosI) := by
  intro I E₁ dec toPosI f
  let stepSig : P.ζ ⟶ P.ζ.snoc (.inductive (blockSig P b syn bev)) := .step .refl
  let e := bev.entry a
  let arity := e.J.allCtorArity (.inl e.sort) c
  let perm := (bev.entryDecor a).ctorPerm (.inl e.sort) c
  have hParamsEq : (E₁.get .here).block.params = I.params.map stepSig := by
    change (I.map stepSig).params = I.params.map stepSig; rfl
  have ⟨_, hExF⟩ := aux_field_exchange_noRec P b syn bev hlay a c
  have h1 := (hExF f).mono (K₂ := .all) (fun _ _ _ => trivial)
  rw [hParamsEq]
  have hcastTEq : ∀ {n₁ n₂ : Nat} (hn : n₁ = n₂)
      (G : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length 0 n₁)
      (A B : Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length n₁),
      (E₁[G] ⊢ A ≡ B typ) →
      E₁[G.castEnd hn] ⊢ A.rename (Fin.cast hn) ≡ B.rename (Fin.cast hn) typ := by
    intro n₁ _ hn _ _ _ h; subst hn
    have hfid : ∀ x : Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length n₁,
        x.rename (Fin.cast (rfl : n₁ = n₁)) = x := fun x => Expr.rename_id x
    simpa only [Tele.castEnd, cast_eq, hfid] using h
  have h2 := hcastTEq (Nat.add_assoc _ _ _) _ _ _ h1
  have hG : (I.params.map stepSig ++ E₁.allFieldTele .here Level.param .var (.inr a) c).castEnd (Nat.add_assoc _ _ _) =
      I.params.map stepSig ++ posFields E₁ .here (.inr a) c := by
    unfold posFields
    have hcastApp : ∀ {n₁ n₂ : Nat} (hn : n₁ = n₂)
        (G₁ : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length 0 bev.fe.np)
        (G₂ : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length bev.fe.np n₁),
        (G₁ ++ G₂).castEnd hn = G₁ ++ G₂.castEnd hn := by intro _ _ hn _ _; subst hn; rfl
    exact hcastApp _ _ _
  have hgetCast : ∀ {n₁ n₂ : Nat} (hn : n₁ = n₂)
      (G : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length 0 n₁)
      (v : Var n₁),
      (G.get v).rename (Fin.cast hn) = Ctx.get (v.cast hn) (G.castEnd hn) := by
    intro n₁ _ hn _ _; subst hn
    have hfid : Fin.cast (rfl : n₁ = n₁) = Ren.id := rfl
    rw [hfid, Expr.rename_id]; rfl
  rw [hgetCast, hG, Expr.rename_rename, ← Expr.subst_vars] at h2
  have hfn2 : (fun w : Var ((blockSig P b syn bev).nparams + (blockSig P b syn bev).allCtorArity (.inr a) c) =>
      (Expr.var (Ren.comp (Fin.cast (Nat.add_assoc _ _ _))
        (auxToPosRen (Nat.le_refl arity) (Nat.add_assoc _ _ _).symm perm) w) :
        Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length
          ((blockSig P b syn bev).nparams + (blockSig P b syn bev).allCtorArity (.inr a) c))) = toPosI := by
    funext w; dsimp only [Ren.comp, auxToPosRen, Perm.invRen, toPosI]
    by_cases hw : w.val < bev.fe.np
    · simp [hw, blockSig]
    · simp only [hw, ↓reduceDIte, blockSig, dec, blockDecor, perm]
      exact congrArg Expr.var (Fin.ext (by simp [hw, e]))
  rw [hfn2] at h2
  exact h2

/-- `Subst.comp` of a mapped, level-instantiated `Fin.append` at a left index. -/
private theorem subst_comp_instL_map_append_left {ζ₁ ζ₂ : Sigs} {ℓ ℓ' m n k p : Nat}
    (pre : ζ₁ ⟶ ζ₂) (ls : Param ℓ → Level ℓ') (u : Fin m → Expr ζ₁ ℓ k) (w : Fin n → Expr ζ₁ ℓ k)
    (τ : Subst ζ₂ ℓ' k p) (q : Fin m) :
    Subst.comp (InstLevel.inst ls (Subst.map pre (Fin.append u w))) τ (Fin.castAdd n q) =
      (((u q).map pre){ls}).subst τ := by
  change ((((Fin.append u w) (Fin.castAdd n q)).map pre){ls}).subst τ = _
  rw [Fin.append_left]

/-- `Subst.comp` of a mapped, level-instantiated `Fin.append` at a right index. -/
private theorem subst_comp_instL_map_append_right {ζ₁ ζ₂ : Sigs} {ℓ ℓ' m n k p : Nat}
    (pre : ζ₁ ⟶ ζ₂) (ls : Param ℓ → Level ℓ') (u : Fin m → Expr ζ₁ ℓ k) (w : Fin n → Expr ζ₁ ℓ k)
    (τ : Subst ζ₂ ℓ' k p) (f : Fin n) :
    Subst.comp (InstLevel.inst ls (Subst.map pre (Fin.append u w))) τ (Fin.natAdd m f) =
      (((w f).map pre){ls}).subst τ := by
  change ((((Fin.append u w) (Fin.natAdd m f)).map pre){ls}).subst τ = _
  rw [Fin.append_right]

/-- The auxiliary sort's positional target index is the container's, lifted along `stepSig`,
`e.us`, and `Subst.liftN auxParams`. -/
private theorem aux_targetIndex_eq (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn) (a : Fin syn.registry.length)
    (c : Fin ((bev.entry a).J.nctors (bev.entry a).sort))
    (k : Fin ((blockSig P b syn bev).allNindices (.inr a))) :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let stepSig : P.ζ ⟶ P.ζ.snoc (.inductive (blockSig P b syn bev)) := .step .refl
    let e := bev.entry a
    let arity := e.J.allCtorArity (.inl e.sort) c
    (((P.E.allTargetIndex e.η Level.param (fun q => .var ⟨q.val, Nat.lt_of_lt_of_le q.isLt (Nat.le_add_right _ _)⟩) (.inl e.sort) c
        (fun f => .var ⟨e.J.nparams + f.val, Nat.add_lt_add_left (Nat.lt_of_lt_of_le f.isLt (Nat.le_add_right _ _)) _⟩) (k.cast e.nidx_eq.symm)).map stepSig){e.us}).subst
        (Subst.liftN (auxParams P b syn bev a) arity) =
      E₁.allTargetIndex .here Level.param (fun q => .var ⟨q.val, Nat.lt_of_lt_of_le q.isLt (Nat.le_add_right _ _)⟩) (.inr a) c
        (fun f => .var ⟨(blockSig P b syn bev).nparams + f.val, Nat.add_lt_add_left (Nat.lt_of_lt_of_le f.isLt (Nat.le_add_right _ _)) _⟩) k := by
  intro I E₁ stepSig e arity
  let preStep : P.E.as ⟶ E₁.as := Env.Prefix.step .refl
  simp only [Env.allTargetIndex, Ctor.targetIndex, Expr.map_subst, Expr.instL_subst,
    Expr.subst_subst, Expr.map_instL, Expr.instL_instL]
  have hblk : (E₁.get (.there e.η)).block = (P.E.get e.η).block.map stepSig :=
    block_map preStep e.η
  have hti : (((E₁.get ((E₁.get .here).block.auxSorts a).head).block.ctors
        ((E₁.get .here).block.auxSorts a).sort
        (c.cast ((E₁.get .here).block.auxSorts a).nctors_eq.symm)).targetIndices
        (k.cast ((E₁.get .here).block.auxSorts a).nindices_eq.symm)) =
      (((P.E.get e.η).block.ctors e.sort c).targetIndices (k.cast e.nidx_eq.symm)).map stepSig := by
    change (((E₁.get (.there e.η)).block.ctors e.sort (c.cast rfl)).targetIndices (k.cast e.nidx_eq.symm)) = _
    rw [hblk]; rfl
  rw [hti]
  have hlsEq : InstLevel.inst e.us (Level.param : Fin e.J.nlevels → Level e.J.nlevels) =
      (E₁.get .here).block.auxLevels a Level.param := by
    funext j; change e.us j = (e.us j){Level.param}; exact (Level.inst_id _).symm
  rw [hlsEq]
  congr 1; funext v; cases v using Fin.addCases with
  | left q =>
    refine (subst_comp_instL_map_append_left _ _ _ _ _ _).trans ?_
    refine Eq.trans ?_ (Fin.append_left _ _ _).symm
    change Subst.liftN (auxParams P b syn bev a) arity (Fin.castAdd arity q) = _
    rw [Subst.liftN_castAdd, Expr.wkN_eq_rename, ← Expr.subst_vars]
    have haux : (((E₁.get .here).block.auxSorts a).params q).instSelf .here = auxParams P b syn bev a q :=
      expr_instSelf_liftSelf_here (auxParams P b syn bev a q)
    simp only [Inductive.auxParams, haux, Expr.instL_param]
    rfl
  | right f =>
    refine (subst_comp_instL_map_append_right _ _ _ _ _ _).trans ?_
    change Subst.liftN (auxParams P b syn bev a) arity
        (Fin.natAdd e.J.nparams ⟨f.val, Nat.lt_of_lt_of_le f.isLt (Nat.le_add_right _ _)⟩) =
      Fin.append _ (fun f => Expr.var ⟨bev.fe.np + f.val, _⟩) (Fin.natAdd _ f)
    rw [Subst.liftN_var, Fin.append_right]
    rfl

/-- Positional target-index typing of the auxiliary sort, from the container's. -/
private theorem aux_posTarget (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn) {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (a : Fin syn.registry.length) (c : Fin ((bev.entry a).J.nctors (bev.entry a).sort)) :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let stepSig : P.ζ ⟶ P.ζ.snoc (.inductive (blockSig P b syn bev)) := .step .refl
    let e := bev.entry a
    let arity := e.J.allCtorArity (.inl e.sort) c
    (E₁[I.params.map stepSig ++ posFields E₁ .here (.inr a) c] ⊢
      Subst.liftN (auxParams P b syn bev a) arity ⊣
      ((P.E.get e.η).block.params.map stepSig){e.us} ++
        (((posFields P.E e.η (.inl e.sort) c).map stepSig){e.us})) →
    ∀ k : Fin ((blockSig P b syn bev).allNindices (.inr a)),
      ∃ tyPos, E₁[(E₁.get .here).block.params ++ posFields E₁ .here (.inr a) c] ⊢
        E₁.allTargetIndex .here Level.param (fun q => .var ⟨q.val, by omega⟩) (.inr a) c
          (fun f => .var ⟨(blockSig P b syn bev).nparams + f.val, by dsimp [IndSig.allCtorArity]; omega⟩) k : tyPos := by
  intro I E₁ stepSig e arity hSubPos k
  have hrfe := aux_container_rowFieldExchange P b syn bev hlay a c
  let preStep : P.E.as ⟶ E₁.as := Env.Prefix.step .refl
  have hK : HeadRuleSet.MapsTo stepSig (.all : HeadRuleSet P.ζ) .all :=
    HeadRuleSet.MapsTo.all_right _ _
  have hParamsEq : (E₁.get .here).block.params = I.params.map stepSig := by
    change (I.map stepSig).params = I.params.map stepSig; rfl
  obtain ⟨_, ⟨tyC, htyC⟩⟩ := hrfe.2.2.2.2.2.2.2.1 (k.cast e.nidx_eq.symm)
  have h1 := (htyC.left.map preStep hK).instLevel e.us
  have hps : preStep.sigs = stepSig := rfl
  rw [hps, Ctx.map_append, Ctx.instL_append] at h1
  have h1 := h1.substitution hSubPos
  refine ⟨((tyC.map stepSig){e.us}).subst (Subst.liftN (auxParams P b syn bev a) arity), ?_⟩
  rw [hParamsEq, ← aux_targetIndex_eq P b syn bev a c k]
  exact h1

/-- **Auxiliary `RowFieldExchange` (`blockOf_aux_rowFieldExchange`):** carries the container's
`RowFieldExchange` along `stepSig`, `e.us`, and `auxParams` into `E₁`. -/
theorem blockOf_aux_rowFieldExchange (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn) {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (a : Fin syn.registry.length) (c : Fin ((bev.entry a).J.nctors (bev.entry a).sort)) :
    RowFieldExchange (P.E.snoc (.inductive (blockOf P b syn bev))) .here
      (blockDecor P b syn bev) (.inr a) c := by
  let I := blockOf P b syn bev
  let E₁ := P.E.snoc (.inductive I)
  let stepSig : P.ζ ⟶ P.ζ.snoc (.inductive (blockSig P b syn bev)) := .step .refl
  let preStep : P.E.as ⟶ E₁.as := Env.Prefix.step .refl
  let dec := blockDecor P b syn bev
  let e := bev.entry a
  let arity := e.J.allCtorArity (.inl e.sort) c
  have hParamsEq : (E₁.get .here).block.params = I.params.map stepSig := by
    change (I.map stepSig).params = I.params.map stepSig; rfl
  have hPosEq : posFields E₁ .here (.inr a) c =
      Ctx.substN (auxParams P b syn bev a) arity
        (((posFields P.E e.η (.inl e.sort) c).map stepSig){e.us}) :=
    aux_posFields_eq P b syn bev a c
  have hPubEq : dec.srcFields (.inr a) c =
      Ctx.substN (auxParams P b syn bev a) arity
        ((((bev.entryDecor a).srcFields (.inl e.sort) c).map stepSig){e.us}) := by
    rw [blockDecor_srcFields_inr_eq, Ctx.map_instL]
  have hParamsWF : E₁[I.params.map stepSig] ⊢ ok := by
    have hps : preStep.sigs = stepSig := rfl
    have h1 := (bev.fe.params_wf.map preStep).appendCtxWF .nil
    rw [hps] at h1; simpa [I, blockOf, Tele.nil_append] using h1
  have hAuxPSub : E₁[I.params.map stepSig] ⊢ auxParams P b syn bev a ⊣
      ((P.E.get e.η).block.params.map stepSig){e.us} :=
    aux_auxParams_substWF P b syn bev a
  obtain ⟨hPubWF_C, hPosWF_C⟩ := aux_container_fieldsWF P b syn bev hlay a c
  have hSubPub : E₁[I.params.map stepSig ++ dec.srcFields (.inr a) c] ⊢
      Subst.liftN (auxParams P b syn bev a) arity ⊣
      ((P.E.get e.η).block.params.map stepSig){e.us} ++
        ((((bev.entryDecor a).srcFields (.inl e.sort) c).map stepSig){e.us}) := by
    rw [hPubEq]; exact SubstEqR.liftN hPubWF_C hAuxPSub
  have hSubPos : E₁[I.params.map stepSig ++ posFields E₁ .here (.inr a) c] ⊢
      Subst.liftN (auxParams P b syn bev a) arity ⊣
      ((P.E.get e.η).block.params.map stepSig){e.us} ++
        (((posFields P.E e.η (.inl e.sort) c).map stepSig){e.us}) := by
    rw [hPosEq]; exact SubstEqR.liftN hPosWF_C hAuxPSub
  have hPubCtxWF : E₁[(E₁.get .here).block.params ++ dec.srcFields (.inr a) c] ⊢ ok := by
    rw [hParamsEq, hPubEq]
    exact (teleWFR_substN hAuxPSub hPubWF_C).appendCtxWF hParamsWF
  have hPosCtxWF : E₁[(E₁.get .here).block.params ++ posFields E₁ .here (.inr a) c] ⊢ ok := by
    rw [hParamsEq, hPosEq]
    exact (teleWFR_substN hAuxPSub hPosWF_C).appendCtxWF hParamsWF
  let toPubI : Subst (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length
      ((blockSig P b syn bev).nparams + (blockSig P b syn bev).allCtorArity (.inr a) c)
      ((blockSig P b syn bev).nparams + (blockSig P b syn bev).allCtorArity (.inr a) c) := fun w =>
    if h : w.val < (blockSig P b syn bev).nparams then .var w
    else .var ⟨(blockSig P b syn bev).nparams + ((dec.ctorPerm (.inr a) c).toLean ⟨w.val - (blockSig P b syn bev).nparams, by omega⟩).val,
      by have := ((dec.ctorPerm (.inr a) c).toLean ⟨w.val - (blockSig P b syn bev).nparams, by omega⟩).isLt; omega⟩
  let toPosI : Subst (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length
      ((blockSig P b syn bev).nparams + (blockSig P b syn bev).allCtorArity (.inr a) c)
      ((blockSig P b syn bev).nparams + (blockSig P b syn bev).allCtorArity (.inr a) c) := fun w =>
    if h : w.val < (blockSig P b syn bev).nparams then .var w
    else .var ⟨(blockSig P b syn bev).nparams + ((dec.ctorPerm (.inr a) c).toMeta ⟨w.val - (blockSig P b syn bev).nparams, by omega⟩).val,
      by have := ((dec.ctorPerm (.inr a) c).toMeta ⟨w.val - (blockSig P b syn bev).nparams, by omega⟩).isLt; omega⟩
  have hToPubWF : E₁[(E₁.get .here).block.params ++ dec.srcFields (.inr a) c] ⊢
      toPubI ⊣ (E₁.get .here).block.params ++ posFields E₁ .here (.inr a) c :=
    aux_toPubWF P b syn bev hlay a c hSubPub hPubCtxWF
  have hToPosWF : E₁[(E₁.get .here).block.params ++ posFields E₁ .here (.inr a) c] ⊢
      toPosI ⊣ (E₁.get .here).block.params ++ dec.srcFields (.inr a) c :=
    aux_toPosWF P b syn bev hlay a c
  have hInv1 : ∀ v : Var ((blockSig P b syn bev).nparams + (blockSig P b syn bev).allCtorArity (.inr a) c),
      (toPubI v).subst toPosI = .var v := by
    exact permSubst_inv _ _ (dec.ctorPerm (.inr a) c).right_inv
  have hInv2 : ∀ v : Var ((blockSig P b syn bev).nparams + (blockSig P b syn bev).allCtorArity (.inr a) c),
      (toPosI v).subst toPubI = .var v := by
    exact permSubst_inv _ _ (dec.ctorPerm (.inr a) c).left_inv
  have hEntry : ∀ f : Fin ((blockSig P b syn bev).allCtorArity (.inr a) c),
      TypeEqR E₁ .all ((E₁.get .here).block.params ++ dec.srcFields (.inr a) c)
        (((E₁.get .here).block.params ++ dec.srcFields (.inr a) c).get
          ⟨(blockSig P b syn bev).nparams + ((dec.ctorPerm (.inr a) c).toLean f).val, by have := ((dec.ctorPerm (.inr a) c).toLean f).isLt; omega⟩)
        ((((E₁.get .here).block.params ++ posFields E₁ .here (.inr a) c).get
          ⟨(blockSig P b syn bev).nparams + f.val, by have := f.isLt; omega⟩).subst toPubI) ∧
      TypeEqR E₁ .all ((E₁.get .here).block.params ++ posFields E₁ .here (.inr a) c)
        (((E₁.get .here).block.params ++ posFields E₁ .here (.inr a) c).get
          ⟨(blockSig P b syn bev).nparams + f.val, by have := f.isLt; omega⟩)
        ((((E₁.get .here).block.params ++ dec.srcFields (.inr a) c).get
          ⟨(blockSig P b syn bev).nparams + ((dec.ctorPerm (.inr a) c).toLean f).val, by have := ((dec.ctorPerm (.inr a) c).toLean f).isLt; omega⟩).subst toPosI) := by
    intro f
    have hRev := aux_entry_rev P b syn bev hlay a c f
    refine ⟨?_, hRev⟩
    have hFwd := (hRev.substitution hToPubWF).symm
    rw [Expr.subst_subst] at hFwd
    have hCompId : Subst.comp toPosI toPubI = Subst.id := funext fun v => hInv2 v
    rw [hCompId, Expr.subst_id] at hFwd
    exact hFwd
  have hTarget : ∀ k : Fin ((blockSig P b syn bev).allNindices (.inr a)),
      (∃ tyPub, E₁[(E₁.get .here).block.params ++ dec.srcFields (.inr a) c] ⊢
        E₁.allTargetIndex .here Level.param (fun q => .var ⟨q.val, by omega⟩) (.inr a) c
          (fun f => .var ⟨(blockSig P b syn bev).nparams + ((dec.ctorPerm (.inr a) c).toLean ⟨f.val, by dsimp [IndSig.allCtorArity]; omega⟩).val,
            by have := ((dec.ctorPerm (.inr a) c).toLean ⟨f.val, by dsimp [IndSig.allCtorArity]; omega⟩).isLt; omega⟩) k ≡
        (E₁.allTargetIndex .here Level.param (fun q => .var ⟨q.val, by omega⟩) (.inr a) c
          (fun f => .var ⟨(blockSig P b syn bev).nparams + f.val, by dsimp [IndSig.allCtorArity]; omega⟩) k).subst toPubI : tyPub) ∧
      (∃ tyPos, E₁[(E₁.get .here).block.params ++ posFields E₁ .here (.inr a) c] ⊢
        E₁.allTargetIndex .here Level.param (fun q => .var ⟨q.val, by omega⟩) (.inr a) c
          (fun f => .var ⟨(blockSig P b syn bev).nparams + f.val, by dsimp [IndSig.allCtorArity]; omega⟩) k ≡
        (E₁.allTargetIndex .here Level.param (fun q => .var ⟨q.val, by omega⟩) (.inr a) c
          (fun f => .var ⟨(blockSig P b syn bev).nparams + ((dec.ctorPerm (.inr a) c).toLean ⟨f.val, by dsimp [IndSig.allCtorArity]; omega⟩).val,
            by have := ((dec.ctorPerm (.inr a) c).toLean ⟨f.val, by dsimp [IndSig.allCtorArity]; omega⟩).isLt; omega⟩) k).subst toPosI : tyPos) := by
    intro k
    obtain ⟨tyPos, htyPos⟩ := aux_posTarget P b syn bev hlay a c hSubPos k
    refine ⟨⟨tyPos.subst toPubI, ?_⟩, ⟨tyPos, ?_⟩⟩
    · rw [← allTargetIndex_subst_toPub dec (.inr a) c k]
      exact htyPos.substitution hToPubWF
    · rw [allTargetIndex_subst_toPos dec (.inr a) c k]
      exact htyPos
  refine ⟨hPubCtxWF, hPosCtxWF, hToPubWF, hToPosWF, hInv1, hInv2, hEntry, hTarget, ?_, ?_⟩
  · intro q
    exact (hEntry ((blockSig P b syn bev).allCtorIhFieldPos (.inr a) c (publicIhCoreIdx dec (.inr a) c q))).1
  · intro q₁ q₂ hlt
    rw [publicIhCoreIdx_blockDecor_aux, publicIhCoreIdx_blockDecor_aux]
    let ev := bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))
    have hkey : ∀ f : Fin ev.recFields.length,
        (((blockDecor P b syn bev).ctorPerm (.inr a) c).toLean ((blockSig P b syn bev).allCtorIhFieldPos (.inr a) c f)).val =
          ev.recFields[f].val := fun f => by
      have hinv := ((bev.entryDecor a).ctorPerm (.inl e.sort) c).left_inv
        ((ev.recFields[f]).cast (bev.dims_aux_nf a c))
      simpa [blockDecor, blockSig, IndSig.allCtorIhFieldPos] using congrArg Fin.val hinv
    change (((blockDecor P b syn bev).ctorPerm (.inr a) c).toLean ((blockSig P b syn bev).allCtorIhFieldPos (.inr a) c q₁)).val <
      (((blockDecor P b syn bev).ctorPerm (.inr a) c).toLean ((blockSig P b syn bev).allCtorIhFieldPos (.inr a) c q₂)).val
    dsimp only; rw [hkey q₁, hkey q₂]
    exact list_filter_finRange_strictMono ev.nf ev.isRec q₁.isLt q₂.isLt hlt

/-! ### 4. Primary `RowFieldExchange` (`blockOf_primary_rowFieldExchange`) -/

private theorem ordBefore_lt_of_lt {ζ₀ : Sigs} {E₀ : Env ζ₀} {ℓ₀ p r : Nat}
    {fe : FormerEv E₀ ℓ₀ (p + r)} {j : Fin (p + r)} (ev : CtorEv fe j)
    (m : Nat) (g : Fin ev.nf) (hg : g.val < m) (hord : ev.isRec g = false) :
    (ev.ordBefore g.val).length < (ev.ordBefore m).length := by
  have hs := ev.ordBefore_succ g
  have h1 : (ev.ordBefore (g.val + 1)).length = (ev.ordBefore g.val).length + 1 := by
    rw [hs]; simp [hord]
  have hmono : ∀ a b, a ≤ b → (ev.ordBefore a).length ≤ (ev.ordBefore b).length := by
    intro a b hab
    have hEq : ev.ordBefore a = (ev.ordBefore b).filter (fun i => decide (i.val < a)) := by
      simp only [CtorEv.ordBefore, List.filter_filter]
      congr 1; funext x
      by_cases h1 : x.val < a <;> by_cases h2 : x.val < b <;> by_cases hr : ev.isRec x <;>
        simp_all
      omega
    rw [hEq]; exact List.length_filter_le _ _
  have h2 := hmono (g.val + 1) m hg
  omega

private theorem ordBefore_getElem_eq_ordFields {ζ₀ : Sigs} {E₀ : Env ζ₀} {ℓ₀ p r : Nat}
    {fe : FormerEv E₀ ℓ₀ (p + r)} {j : Fin (p + r)} (ev : CtorEv fe j)
    (m : Nat) (f : Nat) (hf : f < (ev.ordBefore m).length) :
    (ev.ordFields[f]'(Nat.lt_of_lt_of_le hf (ev.ordBefore_le_ordFields m))) = (ev.ordBefore m)[f]'hf ∧
    ((ev.ordBefore m)[f]'hf).val < m := by
  have hmem : (ev.ordBefore m)[f]'hf ∈ ev.ordBefore m := List.getElem_mem hf
  have hmemF := List.mem_filter.mp hmem
  have hlt : ((ev.ordBefore m)[f]'hf).val < m := by
    have := (Bool.and_eq_true _ _).mp hmemF.2
    exact decide_eq_true_eq.mp this.1
  have hord : ev.isRec ((ev.ordBefore m)[f]'hf) = false := by
    have := (Bool.and_eq_true _ _).mp hmemF.2
    simpa using this.2
  -- Show `(ev.ordBefore m)[f] = ev.ordFields[f]` because `ev.ordBefore m` is a prefix of `ev.ordFields`:
  have hsplit : ev.ordFields = ev.ordBefore m ++
      (List.finRange ev.nf).filter (fun g => decide (m ≤ g.val) && !ev.isRec g) := by
    have hgen : ∀ (l : List (Fin ev.nf)),
        (∀ i₁ i₂ (hi1 : i₁ < l.length) (hi2 : i₂ < l.length), i₁ < i₂ → (l[i₁]'hi1).val < (l[i₂]'hi2).val) →
        l.filter (fun g => !ev.isRec g) =
          l.filter (fun g => decide (g.val < m) && !ev.isRec g) ++
          l.filter (fun g => decide (m ≤ g.val) && !ev.isRec g) := by
      intro l; induction l with
      | nil => intro _; rfl
      | cons x xs ih =>
        intro hmono
        have hmono' : ∀ i₁ i₂ (hi1 : i₁ < xs.length) (hi2 : i₂ < xs.length),
            i₁ < i₂ → (xs[i₁]'hi1).val < (xs[i₂]'hi2).val := fun i₁ i₂ hi1 hi2 hij => by
          simpa using hmono (i₁ + 1) (i₂ + 1) (Nat.succ_lt_succ hi1) (Nat.succ_lt_succ hi2) (Nat.succ_lt_succ hij)
        by_cases hx : x.val < m
        · cases hr : ev.isRec x <;> simp [hx, hr, Nat.not_le_of_lt hx, ih hmono']
        · have hxge : m ≤ x.val := Nat.le_of_not_lt hx
          have hall : ∀ y ∈ xs, m ≤ y.val := by
            intro y hy; obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hy
            have := hmono 0 (k + 1) (Nat.zero_lt_succ _) (Nat.succ_lt_succ hk) (Nat.zero_lt_succ k)
            simp at this; omega
          have hnil : xs.filter (fun g => decide (g.val < m) && !ev.isRec g) = [] := by
            rw [List.filter_eq_nil_iff]; intro y hy; simp [Nat.not_lt_of_ge (hall y hy)]
          have hright : xs.filter (fun g => decide (m ≤ g.val) && !ev.isRec g) = xs.filter (fun g => !ev.isRec g) :=
            List.filter_congr fun y hy => by simp [hall y hy]
          cases hr : ev.isRec x <;> simp [hx, hxge, hr, hnil, hright]
    exact hgen (List.finRange ev.nf) (fun i₁ i₂ hi1 hi2 hij => by simp [hij])
  have heq : ev.ordFields[f]'(Nat.lt_of_lt_of_le hf (ev.ordBefore_le_ordFields m)) = (ev.ordBefore m)[f]'hf := by
    have h1 : (ev.ordBefore m ++ (List.finRange ev.nf).filter (fun g => decide (m ≤ g.val) && !ev.isRec g))[f]'(by rw [← hsplit]; exact Nat.lt_of_lt_of_le hf (ev.ordBefore_le_ordFields m)) =
        (ev.ordBefore m)[f]'hf := List.getElem_append_left hf
    simpa only [hsplit] using h1
  exact ⟨heq, hlt⟩

/-- Free-variable map for collapsed ordinary contexts matching `localMapT xs (np + m + k)`. -/
def ordLocalMap {ζ₀ : Sigs} {E₀ : Env ζ₀} {ℓ₀ p r : Nat} {fe : FormerEv E₀ ℓ₀ (p + r)}
    {j : Fin (p + r)} (ev : CtorEv fe j) (m : Nat) (_hm : m ≤ ev.nf) (k : Nat)
    (xs : List Nat) (x : Nat) : Option (Var (fe.np + (ev.ordBefore m).length + k)) :=
  match xs.idxOf? x with
  | none => none
  | some idx =>
    if h1 : idx < fe.np then some ⟨idx, by omega⟩
    else if h2 : idx < fe.np + m then
      let g' : Fin ev.nf := ⟨idx - fe.np, by omega⟩
      if hord : ev.isRec g' = false then
        some ⟨fe.np + (ev.ordBefore g'.val).length, by
          have := ordBefore_lt_of_lt ev m g' (by dsimp [g']; omega) hord; omega⟩
      else none
    else if h3 : idx < fe.np + m + k then
      some ⟨fe.np + (ev.ordBefore m).length + (idx - (fe.np + m)), by omega⟩
    else none

/-- Prefix substitution from `ordCtx P ev m hm` into `stageCtx↾m` (`bev.fe.np + m`). -/
def toPubPrefix {ζ : Sigs} {ζ₀ : Sigs} {E₀ : Env ζ₀} {ℓ ℓ₀ p r : Nat}
    {fe : FormerEv E₀ ℓ₀ (p + r)} {j : Fin (p + r)} (ev : CtorEv fe j)
    (m : Nat) (_hm : m ≤ ev.nf) :
    Subst ζ ℓ (fe.np + (ev.ordBefore m).length) (fe.np + m) :=
  fun v =>
    if hv : v.val < fe.np then .var ⟨v.val, by omega⟩
    else
      let f := v.val - fe.np
      have hf : f < (ev.ordBefore m).length := by omega
      .var ⟨fe.np + ((ev.ordBefore m)[f]'hf).val, by
        have := (ordBefore_getElem_eq_ordFields ev m f hf).2; omega⟩

theorem ordLocalMap_spec (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn) {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    {j : Fin (b.types.length + syn.registry.length)} {cExp : Fin (ctorsOfT syn.outss j.val)}
    (m : Nat) (hm : m ≤ (bev.ctor j cExp).nf)
    (k : Nat) (extra : List Nat) (t : OpenTerm)
    (_hNd : (syn.P.map Prod.fst ++ ((syn.fields j cExp).take m).map Prod.fst ++ extra).Nodup)
    (hIndep : ∀ y ∈ recIdsBeforeT (syn.fields j cExp) (syn.exits j cExp) m, t.freeIn y = false) :
    let ev := bev.ctor j cExp
    let xs := syn.P.map Prod.fst ++ ((syn.fields j cExp).take m).map Prod.fst ++ extra
    (OpenTerm.close bev.priv t).FreeOK (fun x =>
      ∀ v₁, localMapT xs (bev.fe.np + m + k) x = some v₁ →
        ∃ v₂, ordLocalMap ev m hm k xs x = some v₂ ∧
          (collapseSubst P ev m hm).liftN k v₁ = .var v₂) ∧
    (∀ x v₁ v₂, localMapT xs (bev.fe.np + m + k) x = some v₁ →
      ordLocalMap ev m hm k xs x = some v₂ →
      (Expr.var v₁ : Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length (bev.fe.np + m + k)) =
        (toPubPrefix ev m hm).liftN k v₂) := by
  intro ev xs
  have hnp : (syn.P.map Prod.fst).length = bev.fe.np := by
    have h1 := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    simp [h1, bev.np_eq]
  have hmlen : ((syn.fields j cExp).take m).length = m := by
    have h1 := bev.dims_ctor j cExp; simp; rw [← h1]; exact hm
  have hExitMatch : ∀ (g' : Fin ev.nf),
      ev.isRec g' = true →
      ∃ t' idx', syn.exits j cExp ⟨g'.val, by rw [← bev.dims_ctor]; exact g'.isLt⟩ = .recursive t' idx' := by
    intro g' hrec
    have hex := bev.reads.2.2.1 j cExp ⟨g'.val, by rw [← bev.dims_ctor]; exact g'.isLt⟩
    dsimp only at hex
    cases hs : syn.exits j cExp ⟨g'.val, by rw [← bev.dims_ctor]; exact g'.isLt⟩ with
    | ordinary =>
      rw [hs] at hex
      cases he : ev.exit g' with
      | ordinary _ _ => simp [CtorEv.isRec, he] at hrec
      | recursive _ _ _ _ _ _ => simp [ev, he] at hex
    | recursive t' idx' => exact ⟨t', idx', rfl⟩
  refine ⟨openTerm_close_freeOK bev.priv ?_, ?_⟩
  · intro x hfx v₁ hloc
    unfold localMapT at hloc
    cases hidx : xs.idxOf? x with
    | none => rw [hidx] at hloc; cases hloc
    | some idx =>
      simp only [hidx] at hloc
      split at hloc
      · next hlt =>
        cases hloc
        by_cases h1 : idx < bev.fe.np
        · refine ⟨⟨idx, by omega⟩, by simp [ordLocalMap, hidx, h1], ?_⟩
          have hv1 : (⟨idx, hlt⟩ : Var (bev.fe.np + m + k)) = (⟨idx, by omega⟩ : Var (bev.fe.np + m)).castAdd k := Fin.ext rfl
          rw [hv1, subst_liftN_castAdd_rename, collapseSubst_param P ev m hm ⟨idx, h1⟩]
          rfl
        · by_cases h2 : idx < bev.fe.np + m
          · let g' : Fin ev.nf := ⟨idx - bev.fe.np, by dsimp [ev]; omega⟩
            have hord : ev.isRec g' = false := by
              by_contra hne
              have hrec : ev.isRec g' = true := Bool.eq_true_of_not_eq_false hne
              obtain ⟨t', idx', hex⟩ := hExitMatch g' hrec
              -- Show `x ∈ recIdsBeforeT ... m`:
              have hltXs : idx < xs.length := (List.idxOf?_eq_some_iff.mp hidx).1
              have hxEq : xs[idx]'hltXs = x := (List.idxOf?_eq_some_iff.mp hidx).2.1
              have hg'Lt : g'.val < (syn.fields j cExp).length := by rw [← bev.dims_ctor]; exact g'.isLt
              have hxsGet : xs[idx]'hltXs = ((syn.fields j cExp)[g'.val]'hg'Lt).1 := by
                have hlen1 : idx < (syn.P.map Prod.fst ++ ((syn.fields j cExp).take m).map Prod.fst).length := by
                  simp only [List.length_append, List.length_map, hnp, hmlen]; omega
                dsimp only [xs]
                rw [List.getElem_append_left hlen1, List.getElem_append_right (by omega)]
                simp [hnp, g']
              have hxF : x = ((syn.fields j cExp)[g'.val]'hg'Lt).1 := by rw [← hxEq, hxsGet]
              have hxMem : x ∈ recIdsBeforeT (syn.fields j cExp) (syn.exits j cExp) m := by
                unfold recIdsBeforeT
                rw [List.mem_filterMap]
                refine ⟨⟨g'.val, hg'Lt⟩, List.mem_finRange _, ?_⟩
                have hg'm : g'.val < m := by dsimp [g']; omega
                simp [hg'm, hex, hxF]
              have hfFalse := hIndep x hxMem
              rw [hfx] at hfFalse; cases hfFalse
            refine ⟨⟨bev.fe.np + (ev.ordBefore g'.val).length, by
              have := ordBefore_lt_of_lt ev m g' (by dsimp [g']; omega) hord; omega⟩,
              by simp [ordLocalMap, hidx, h1, h2, g', hord], ?_⟩
            have hv1 : (⟨idx, hlt⟩ : Var (bev.fe.np + m + k)) =
                (⟨bev.fe.np + g'.val, by dsimp [g']; omega⟩ : Var (bev.fe.np + m)).castAdd k :=
              Fin.ext (by dsimp [g']; omega)
            rw [hv1, subst_liftN_castAdd_rename, collapseSubst_ordField P ev m hm g' (by dsimp [g']; omega) hord]
            rfl
          · refine ⟨⟨bev.fe.np + (ev.ordBefore m).length + (idx - (bev.fe.np + m)), by omega⟩,
              by simp [ordLocalMap, hidx, h1, h2, hlt], ?_⟩
            have hv1 : (⟨idx, hlt⟩ : Var (bev.fe.np + m + k)) =
                Fin.natAdd (bev.fe.np + m) ⟨idx - (bev.fe.np + m), by omega⟩ :=
              Fin.ext (by simp; omega)
            rw [hv1, Subst.liftN_var]; rfl
      · cases hloc
  · intro x v₁ v₂ hloc hord
    unfold localMapT at hloc; unfold ordLocalMap at hord
    cases hidx : xs.idxOf? x with
    | none => rw [hidx] at hloc; cases hloc
    | some idx =>
      simp only [hidx] at hloc hord
      split at hloc
      · next hlt =>
        cases hloc
        by_cases h1 : idx < bev.fe.np
        · simp only [h1, ↓reduceDIte, Option.some.injEq] at hord
          subst hord
          have hv2 : (⟨idx, by omega⟩ : Var (bev.fe.np + (ev.ordBefore m).length + k)) =
              (⟨idx, by omega⟩ : Var (bev.fe.np + (ev.ordBefore m).length)).castAdd k := Fin.ext rfl
          rw [hv2, subst_liftN_castAdd_rename]
          simp [toPubPrefix, h1]
        · by_cases h2 : idx < bev.fe.np + m
          · let g' : Fin ev.nf := ⟨idx - bev.fe.np, by dsimp [ev]; omega⟩
            simp only [h1, h2, ↓reduceDIte] at hord
            split at hord
            · next hord' =>
              cases hord
              have hltOrd := ordBefore_lt_of_lt ev m g' (by dsimp [g']; omega) hord'
              have hv2 : (⟨bev.fe.np + (ev.ordBefore g'.val).length, by omega⟩ :
                  Var (bev.fe.np + (ev.ordBefore m).length + k)) =
                  (⟨bev.fe.np + (ev.ordBefore g'.val).length, by omega⟩ :
                    Var (bev.fe.np + (ev.ordBefore m).length)).castAdd k := Fin.ext rfl
              rw [hv2, subst_liftN_castAdd_rename]
              simp only [toPubPrefix, show ¬ (bev.fe.np + (ev.ordBefore g'.val).length < bev.fe.np) by omega,
                ↓reduceDIte, Nat.add_sub_cancel_left]
              have hget := (ordBefore_getElem_eq_ordFields ev m (ev.ordBefore g'.val).length hltOrd).1
              have hget2 := ev.ordFields_get_ordBefore g' hord'
              have hval : ((ev.ordBefore m)[(ev.ordBefore g'.val).length]'hltOrd).val = g'.val := by
                rw [← hget]; exact congrArg Fin.val hget2
              exact congrArg Expr.var (Fin.ext (by simp [hval, g']; omega))
            · cases hord
          · simp only [h1, h2, hlt, ↓reduceDIte, Option.some.injEq] at hord
            subst hord
            have hv2 : (⟨bev.fe.np + (ev.ordBefore m).length + (idx - (bev.fe.np + m)), by omega⟩ :
                Var (bev.fe.np + (ev.ordBefore m).length + k)) =
                Fin.natAdd (bev.fe.np + (ev.ordBefore m).length) ⟨idx - (bev.fe.np + m), by omega⟩ :=
              Fin.ext (by simp)
            rw [hv2, Subst.liftN_var]
            exact congrArg Expr.var (Fin.ext (by simp; omega))
      · cases hloc

/-- Helper: `CtxEquiv` of prefix `teleTake` from full `CtxEquiv`. -/
private theorem ctxEquiv_teleTake {ζ : Sigs} {E : Env ζ} {ℓ a n : Nat}
    {G : Ctx ζ ℓ 0 a} {Φ₁ Φ₂ : Ctx ζ ℓ a (a + n)}
    (hEq : CtxEquiv E (G ++ Φ₁) (G ++ Φ₂)) :
    ∀ (m : Nat) (hm : m ≤ n), CtxEquiv E (G ++ teleTake Φ₁ m hm) (G ++ teleTake Φ₂ m hm) := by
  have hprefix : ∀ {b : Nat} {Γ₁ Γ₂ : Ctx ζ ℓ 0 b} (k : Nat) (hk : k ≤ b),
      CtxEquiv E Γ₁ Γ₂ → CtxEquiv E (Tele.split (Nat.zero_le _) (b - k) (Γ₁.castEnd (by omega : b = k + (b - k)))).1
        (Tele.split (Nat.zero_le _) (b - k) (Γ₂.castEnd (by omega : b = k + (b - k)))).1 := by
    intro b Γ₁ Γ₂ k hk h
    have hsplit : ∀ (d : Nat) {c : Nat} {A₁ A₂ : Ctx ζ ℓ 0 (c + d)},
        CtxEquiv E A₁ A₂ → CtxEquiv E (Tele.split (Nat.zero_le _) d A₁).1 (Tele.split (Nat.zero_le _) d A₂).1 := by
      intro d; induction d with
      | zero => intro c A₁ A₂ hA; exact hA
      | succ d ihd =>
        intro c A₁ A₂ hA
        cases A₁ with | snoc A₁' t₁ =>
        cases A₂ with | snoc A₂' t₂ =>
        cases hA with | snoc h' _ =>
        exact ihd h'
    have hcast : ∀ {n₁ n₂ : Nat} (hn : n₁ = n₂) {A₁ A₂ : Ctx ζ ℓ 0 n₁},
        CtxEquiv E A₁ A₂ → CtxEquiv E (A₁.castEnd hn) (A₂.castEnd hn) := by
      intro _ _ hn _ _ hA; subst hn; exact hA
    exact hsplit (b - k) (hcast (by omega) h)
  intro m hm
  have h1 := hprefix (a + m) (by omega) hEq
  have hSplitApp : ∀ (Φ : Ctx ζ ℓ a (a + n)),
      (Tele.split (Nat.zero_le _) (a + n - (a + m)) ((G ++ Φ).castEnd (by omega))).1 =
        G ++ teleTake Φ m hm := by
    intro Φ
    unfold teleTake
    have hsub : a + n - (a + m) = n - m := by omega
    have hgen : ∀ (d : Nat) (h1 : a + n = a + m + d) (h2 : a + n = a + m + d),
        (Tele.split (Nat.zero_le _) d ((G ++ Φ).castEnd h1)).1 =
          G ++ (Tele.split (Nat.le_add_right a m) d (Φ.castEnd h2)).1 := by
      intro d; induction d with
      | zero =>
        intro h1 h2
        have hnm : n = m := by omega
        subst hnm; rfl
      | succ d ihd =>
        intro h1 h2
        have hgo : ∀ {e : Nat} (he : e = a + m + (d + 1)) (Ψ : Ctx ζ ℓ a e),
            (Tele.split (Nat.zero_le _) (d + 1) ((G ++ Ψ).castEnd he)).1 =
              G ++ (Tele.split (Nat.le_add_right a m) (d + 1) (Ψ.castEnd he)).1 := by
          intro e he Ψ; subst he
          cases Ψ with
          | snoc Ψ' A =>
            change (Tele.split (Nat.zero_le _) d (G ++ Ψ')).1 = G ++ (Tele.split (Nat.le_add_right a m) d Ψ').1
            have hgo2 : ∀ (r : Nat) {e' : Nat} (he' : e' = a + m + r) (Θ : Ctx ζ ℓ a e'),
                (Tele.split (Nat.zero_le _) r ((G ++ Θ).castEnd he')).1 =
                  G ++ (Tele.split (Nat.le_add_right a m) r (Θ.castEnd he')).1 := by
              intro r; induction r with
              | zero => intro e' he' Θ; subst he'; rfl
              | succ r ihr =>
                intro e' he' Θ; subst he'
                cases Θ with
                | snoc Θ' B => exact ihr rfl Θ'
            exact hgo2 d rfl Ψ'
        exact hgo h1 Φ
    have h2 := hgen (n - m) (by omega) (by omega)
    have h3 : ∀ (d1 d2 : Nat) (hd : d1 = d2) (hd1 : a + n = a + m + d1) (hd2 : a + n = a + m + d2),
        (Tele.split (Nat.zero_le _) d1 ((G ++ Φ).castEnd hd1)).1 =
          (Tele.split (Nat.zero_le _) d2 ((G ++ Φ).castEnd hd2)).1 := by
      intro d1 _ hd _ _; subst hd; rfl
    rw [h3 (a + n - (a + m)) (n - m) hsub (by omega) (by omega), h2]
  rwa [hSplitApp Φ₁, hSplitApp Φ₂] at h1

private abbrev primStagePref (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length)
    (m : Nat) (hm : m ≤ (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).nf) :
    Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length 0 (bev.fe.np + m) :=
  ((blockOf P b syn bev).params.map (Sigs.Prefix.step (sig := .inductive (blockSig P b syn bev)) .refl)) ++
    teleTake (extMapCtx P b syn bev (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).Φ) m hm

private theorem primStagePref_eq (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length)
    (m : Nat) (hm : m ≤ (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).nf) :
    primStagePref P b syn bev s c m hm =
      extMapCtx P b syn bev (bev.fe.paramsUp (b.types.length + syn.registry.length) ++
        teleTake (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).Φ m hm) := by
  unfold primStagePref extMapCtx
  rw [axMapCtx_append]
  congr 1
  · simp only [FormerEv.paramsUp]
    exact (axMapCtx_of_prefix (Sigs.Prefix.step (sig := .inductive (blockSig P b syn bev)) .refl) (extTerm P b syn bev) bev.fe.params).symm
  · exact (axMapCtx_teleTake (Sigs.Prefix.step (sig := .inductive (blockSig P b syn bev)) .refl) (extTerm P b syn bev) _ m hm).symm

private theorem primStagePref_wf (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length)
    (m : Nat) (hm : m ≤ (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).nf) :
    (P.E.snoc (.inductive (blockOf P b syn bev)))[primStagePref P b syn bev s c m hm] ⊢ ok := by
  rw [primStagePref_eq]
  have h1 := (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).ctxWF_prefix m hm
  have h2 := (teleWFR_mono (K₂ := .all) (fun _ _ _ => trivial) (extMap_teleWF P b syn bev hlay (ctxWF_to_teleWF h1))).appendCtxWF .nil
  simpa [extMapCtx, axMapCtx, Tele.nil_append] using h2

private theorem expr_var_wk {ζ : Sigs} {ℓ n : Nat} (x : Var n) :
    (Expr.var x : Expr ζ ℓ n).wk = .var x.castSucc :=
  congrArg Expr.var (Ren.wkFrom_of_lt x x.isLt)

private theorem toPubPrefix_wk_succ {ζ : Sigs} {ζ₀ : Sigs} {E₀ : Env ζ₀} {ℓ ℓ₀ p r : Nat}
    {fe : FormerEv E₀ ℓ₀ (p + r)} {j : Fin (p + r)} (ev : CtorEv fe j) (m : Nat) (hm : m + 1 ≤ ev.nf)
    (v : Var (fe.np + (ev.ordBefore m).length)) (w : Var (fe.np + (ev.ordBefore (m + 1)).length))
    (hvw : v.val = w.val) :
    (toPubPrefix (ζ := ζ) (ℓ := ℓ) ev m (Nat.le_of_succ_le hm) v).wk = toPubPrefix ev (m + 1) hm w := by
  obtain ⟨v, hv⟩ := v
  obtain ⟨w, hw⟩ := w
  dsimp only at hvw
  subst hvw
  dsimp only [toPubPrefix]
  by_cases hvp : v < fe.np
  · rw [dite_eq_left hvp, dite_eq_left hvp]; exact expr_var_wk _
  · rw [dite_eq_right hvp, dite_eq_right hvp]
    have hf1 : v - fe.np < (ev.ordBefore m).length := by omega
    have hf2 : v - fe.np < (ev.ordBefore (m + 1)).length := by omega
    have hval : ((ev.ordBefore m)[v - fe.np]'hf1).val = ((ev.ordBefore (m + 1))[v - fe.np]'hf2).val := by
      rw [← (ordBefore_getElem_eq_ordFields ev m (v - fe.np) hf1).1,
        ← (ordBefore_getElem_eq_ordFields ev (m + 1) (v - fe.np) hf2).1]
    refine (expr_var_wk _).trans (congrArg Expr.var (Fin.ext ?_))
    exact congrArg (fe.np + ·) hval

private theorem prim_ordPhase (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length) :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let stepSig : P.ζ ⟶ P.ζ.snoc (.inductive (blockSig P b syn bev)) := .step .refl
    let j := Fin.castAdd syn.registry.length s
    let cExp := c.cast (bev.dims_prim_ctors s)
    let ev := bev.ctor j cExp
    ∀ (m : Nat) (hm : m ≤ ev.nf),
      (E₁[primStagePref P b syn bev s c m hm] ⊢ toPubPrefix ev m hm ⊣ (ordCtx P ev m hm).map stepSig) ∧
      (∀ (g : Fin ev.nf) (_hg : g.val < m) (hord : ev.isRec g = false),
        E₁[primStagePref P b syn bev s c g.val g.isLt.le] ⊢
          extMap P b syn bev (teleAt ev.Φ g) ≡
            ((collapseExpr P ev g.val g.isLt.le (ev.ordValAux g hord)).map stepSig).subst
              (toPubPrefix ev g.val g.isLt.le) typ) := by
  intro I E₁ stepSig j cExp ev
  let stagePref := primStagePref P b syn bev s c
  have hStagePrefEq := primStagePref_eq P b syn bev s c
  have hStagePrefWF := primStagePref_wf P b syn bev hlay s c
  have hE₁ : EnvWF E₁ := blockOf_envWF P b syn bev hlay
  intro m; induction m with
    | zero =>
      intro hm
      refine ⟨?_, fun _ hg _ => absurd hg (Nat.not_lt_zero _)⟩
      have hst0 : stagePref 0 hm = I.params.map stepSig := by
        dsimp only [stagePref, primStagePref]; rw [teleTake_zero]; rfl
      intro v
      have hv : v.val < bev.fe.np := by
        have := v.isLt; simp [CtorEv.ordBefore_zero] at this; exact this
      simp only [toPubPrefix, hv, ↓reduceDIte]
      have hsubId : (((ordCtx P ev 0 hm).map stepSig).get v).subst (toPubPrefix ev 0 hm) =
          (stagePref 0 hm).get ⟨v.val, by omega⟩ := by
        have h1 : ∀ (a : Nat) (ha : a = 0)
            (G₁ : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length 0 (bev.fe.np + a))
            (σ : Subst (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length (bev.fe.np + a) (bev.fe.np + 0))
            (hG : G₁ = (I.params.map stepSig).castEnd (congrArg (bev.fe.np + ·) ha.symm))
            (hσ : ∀ w : Var (bev.fe.np + a), σ w = .var ⟨w.val, by omega⟩)
            (w : Var (bev.fe.np + a)),
            (G₁.get w).subst σ = (I.params.map stepSig).get ⟨w.val, by have := w.isLt; dsimp [blockSig]; omega⟩ := by
          intro a ha G₁ σ hG hσ w; subst ha; subst hG
          have hσId : σ = Subst.id := funext fun u => by simpa [Subst.id] using hσ u
          rw [hσId, Expr.subst_id]; rfl
        rw [hst0]
        exact h1 (ev.ordBefore 0).length (by simp [CtorEv.ordBefore_zero])
          ((ordCtx P ev 0 hm).map stepSig) (toPubPrefix ev 0 hm)
          (by simp [ordCtx, Ctx.map, Tele.map_castEnd, I, blockOf])
          (fun w => by simp [toPubPrefix, show w.val < bev.fe.np by have := w.isLt; simp [CtorEv.ordBefore_zero] at this; exact this]) v
      rw [hsubId]
      exact (hStagePrefWF 0 hm).var ⟨v.val, by omega⟩
    | succ m ihm =>
      intro hm
      have ⟨hSubM, hConvM⟩ := ihm (Nat.le_of_succ_le hm)
      let g : Fin ev.nf := ⟨m, hm⟩
      have hStageSucc : primStagePref P b syn bev s c (m + 1) hm = (primStagePref P b syn bev s c m (Nat.le_of_succ_le hm)).snoc (extMap P b syn bev (teleAt ev.Φ g)) := by
        dsimp only [primStagePref]
        rw [teleTake_succ (extMapCtx P b syn bev ev.Φ) g]
        change (I.params.map stepSig ++ teleTake (extMapCtx P b syn bev ev.Φ) m _).snoc _ = _
        congr 1
        rw [extMap, extMapCtx, ← axMapCtx_teleAt]
      cases hExit : ev.exit g with
      | recursive arityR Δ t' κ hΔ hconv =>
        have hlen : (ev.ordBefore (m + 1)).length = (ev.ordBefore m).length := by
          have hs := ev.ordBefore_succ g
          change (ev.ordBefore (m + 1)).length = (ev.ordBefore m).length + if ev.isRec g then 0 else 1 at hs
          rw [hs]; simp [CtorEv.isRec, hExit]
        have hordEq : ordCtx P ev (m + 1) hm = (ordCtx P ev m (Nat.le_of_succ_le hm)).castEnd (congrArg (bev.fe.np + ·) hlen.symm) := by
          conv_lhs => unfold ordCtx
          dsimp only
          split
          · rename_i hE; rw [hExit] at hE; cases hE
          · rfl
        refine ⟨?_, fun g' hg' hord' => ?_⟩
        · intro v
          rw [hStageSucc]
          have hv' : v.val < bev.fe.np + (ev.ordBefore m).length := by omega
          have h1 := Defeq.wk (extMap P b syn bev (teleAt ev.Φ g)) (hSubM ⟨v.val, hv'⟩)
          have hL : (toPubPrefix (ζ := P.ζ.snoc (.inductive (blockSig P b syn bev))) (ℓ := syn.universes.length) ev m (Nat.le_of_succ_le hm) ⟨v.val, hv'⟩).wk =
              toPubPrefix ev (m + 1) hm v := toPubPrefix_wk_succ ev m hm ⟨v.val, hv'⟩ v rfl
          have hR : ((((ordCtx P ev m (Nat.le_of_succ_le hm)).map stepSig).get ⟨v.val, hv'⟩).subst
                (toPubPrefix ev m (Nat.le_of_succ_le hm))).wk =
              (((ordCtx P ev (m + 1) hm).map stepSig).get v).subst (toPubPrefix ev (m + 1) hm) := by
            rw [hordEq]
            have hmapCast : ∀ {n₁ n₂ : Nat} (hn : n₁ = n₂) (G : Ctx P.ζ syn.universes.length 0 n₁),
                Ctx.map stepSig (G.castEnd hn) = (Ctx.map stepSig G).castEnd hn := by
              intro _ _ hn _; subst hn; rfl
            rw [hmapCast]
            have hgetCast : ∀ {n₁ n₂ : Nat} (hn : n₁ = n₂) (G : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length 0 n₁) (w : Var n₂),
                Ctx.get w (G.castEnd hn) = (Ctx.get (w.cast hn.symm) G).rename (Fin.cast hn) := by
              intro _ _ hn _ _; subst hn; exact (Expr.rename_id _).symm
            rw [hgetCast, Expr.rename_subst, Expr.wk, Expr.wkFrom, Expr.subst_rename]
            congr 1; funext u
            exact toPubPrefix_wk_succ ev m hm u _ rfl
          rw [hL, hR] at h1; exact h1
        · have hg'lt : g'.val < m := by
            by_contra hge
            have hEq : g' = g := Fin.ext (show g'.val = m by omega)
            subst hEq; have : ev.isRec g = true := by simp [CtorEv.isRec, hExit]
            rw [hord'] at this; cases this
          exact hConvM g' hg'lt hord'
      | ordinary O hconv =>
        have hlen : (ev.ordBefore (m + 1)).length = (ev.ordBefore m).length + 1 := by
          have hs := ev.ordBefore_succ g
          change (ev.ordBefore (m + 1)).length = (ev.ordBefore m).length + if ev.isRec g then 0 else 1 at hs
          rw [hs]; simp [CtorEv.isRec, hExit]
        have hordG : ev.isRec g = false := by simp [CtorEv.isRec, hExit]
        -- Compare `extMap (teleAt ev.Φ g)` with `((collapseExpr P ev m _ O).map stepSig).subst (toPubPrefix ev m _)` in `stagePref m _`:
        have hConvG : E₁[stagePref m (Nat.le_of_succ_le hm)] ⊢
            extMap P b syn bev (teleAt ev.Φ g) ≡
              ((collapseExpr P ev m (Nat.le_of_succ_le hm) O).map stepSig).subst
                (toPubPrefix ev m (Nat.le_of_succ_le hm)) typ := by
          -- Step 1: `extMap (teleAt ev.Φ g) ≡ extMap O` from `ev.ann_conv g` and `hconv`:
          have h1 : E₁[stagePref m (Nat.le_of_succ_le hm)] ⊢
              extMap P b syn bev (teleAt ev.Φ g) ≡ extMap P b syn bev O typ := by
            dsimp only [stagePref]; rw [hStagePrefEq m (Nat.le_of_succ_le hm)]
            exact (extMap_typeEq P b syn bev hlay (.single ⟨ev.u g, (ev.ann_conv g).symm.trans hconv⟩)).mono
              (fun _ _ _ => trivial)
          -- Step 2: `extMap O ≡ ((collapseExpr ... O).map stepSig).subst (toPubPrefix ev m _)` via `clean_extMap_eq_collapse`:
          have hWalk := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j cExp
            ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩
          have hExRead := bev.reads.2.2.1 j cExp ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩
          dsimp only at hExRead
          have hsOrd : syn.exits j cExp ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩ = .ordinary := by
            cases hs : syn.exits j cExp ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩ with
            | ordinary => rfl
            | recursive _ _ => rw [hs] at hExRead; simp [ev, hExit] at hExRead
          rw [hsOrd] at hExRead
          have hRdO : Reads bev.fe.expEnv .all
              (expAxRoles P bev.fe bev.primNames_nodup bev.priv bev.priv_inj bev.priv_fresh bev.names_fresh)
              syn.universes bev.universes_nodup
              (LocalContext.ofCtx ((bev.fe.paramsUp (b.types.length + syn.registry.length) ++
                teleTake ev.Φ m (Nat.le_of_succ_le hm)) ++
                (.nil : Ctx (famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length)) syn.universes.length (bev.fe.np + m) (bev.fe.np + m))))
              (localMapT (syn.P.map Prod.fst ++ ((syn.fields j cExp).take m).map Prod.fst) (bev.fe.np + m))
              (OpenTerm.close bev.priv (OpenTermH.bindRaw false
                (syn.args j cExp ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩)
                (syn.tails j cExp ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩))) O := by
            have hEq : (bev.ctor j cExp).exit ⟨g.val, g.isLt⟩ = .ordinary O hconv := hExit
            rw [hEq] at hExRead
            simpa only [Tele.append_nil] using hExRead.1
          let tO : OpenTerm := OpenTermH.bindRaw false
            (syn.args j cExp ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩)
            (syn.tails j cExp ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩)
          have ⟨hArgsCl, hTailCl⟩ := fieldWalk_closedAt P b syn hlay j cExp
            ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩
          have htO_cl : (OpenTerm.close bev.priv tO).ClosedAt 0 :=
            openTerm_close_closedAt bev.priv (openTerm_closedAt_bindRaw hArgsCl hTailCl)
          have ⟨hArgsAv, hTailAv⟩ := primary_fieldWalk_avoidsPriv_args_tail P b syn bev hlay s c
            ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩
          have htO_avP : tO.AvoidsPriv bev.priv := avoidsPriv_bindRaw hArgsAv hTailAv
          have hTailClean := hWalk.2.1; rw [hsOrd] at hTailClean
          have htO_men : OpenTerm.mentions _ tO = false :=
            openTerm_mentions_bindRaw_false
              (fun a ha => (openTerm_fieldWalk_avoid_indep hWalk.1 a ha).1) hTailClean.1
          have htO_indep : ∀ y ∈ recIdsBeforeT (syn.fields j cExp) (syn.exits j cExp) m, tO.freeIn y = false :=
            fun y hy => openTerm_freeIn_bindRaw_false
              (fun a ha => (openTerm_fieldWalk_avoid_indep hWalk.1 a ha).2 y hy) (hTailClean.2 y hy)
          have htO_av := avoidsPriv_close_avoidsNames P b syn bev tO htO_avP htO_men
          have hNdM : (syn.P.map Prod.fst ++ ((syn.fields j cExp).take m).map Prod.fst ++ []).Nodup := by
            have hOpen := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j cExp
            have hNdFull := hOpen.2.2.2.2.1
            have hsub : (syn.P.map Prod.fst ++ ((syn.fields j cExp).take m).map Prod.fst).Sublist
                (syn.P.map Prod.fst ++ (syn.fields j cExp).map Prod.fst) :=
              List.Sublist.append (List.Sublist.refl _) ((List.take_sublist m _).map _)
            simpa using hNdFull.sublist hsub
          have ⟨hFrCol, hPhiEq⟩ := ordLocalMap_spec P b syn bev hlay m (Nat.le_of_succ_le hm) 0 ([] : List Nat) tO hNdM htO_indep
          have hClean := clean_extMap_eq_collapse P b syn bev hlay m (Nat.le_of_succ_le hm)
            (d := 0) (k := 0) (Δ := .nil) (Γ := stagePref m (Nat.le_of_succ_le hm))
            (ρ_exp := Subst.id) (σ_col := toPubPrefix ev m (Nat.le_of_succ_le hm))
            (φ₁ := localMapT (syn.P.map Prod.fst ++ ((syn.fields j cExp).take m).map Prod.fst) (bev.fe.np + m))
            (φ₂ := ordLocalMap ev m (Nat.le_of_succ_le hm) 0 (syn.P.map Prod.fst ++ ((syn.fields j cExp).take m).map Prod.fst))
            (t := OpenTerm.close bev.priv tO) (e := O) (T := .sort (ev.u g))
            hE₁ (hStagePrefWF m (Nat.le_of_succ_le hm)) .nil
            (by rw [Tele.append_nil, ← hStagePrefEq m (Nat.le_of_succ_le hm)]; exact SubstWF.id (hStagePrefWF m (Nat.le_of_succ_le hm)))
            hSubM (fun _ hi => absurd hi (Nat.not_lt_zero _)) (fun _ hi => absurd hi (Nat.not_lt_zero _))
            htO_cl
            (by simpa [List.append_nil] using hFrCol)
            (fun x v₁ v₂ h1 h2 => Or.inl (by exact hPhiEq x v₁ v₂ (by simpa [List.append_nil] using h1) (by simpa [List.append_nil] using h2)))
            htO_av hRdO hconv.right
          rw [Expr.subst_id, Expr.subst_id] at hClean
          exact h1.trans (.single ⟨ev.u g, hClean⟩)
        -- Now extend `hSubM` to `m + 1` and record `hConvG`:
        refine ⟨?_, fun g' hg' hord' => ?_⟩
        · have hordSucc : ordCtx P ev (m + 1) hm =
              ((ordCtx P ev m (Nat.le_of_succ_le hm)).snoc
                (collapseExpr P ev m (Nat.le_of_succ_le hm) O)).castEnd (congrArg (bev.fe.np + ·) hlen.symm) := by
            conv_lhs => unfold ordCtx
            dsimp only
            split
            · rename_i O' hconv' hE; rw [hExit] at hE; cases hE; rfl
            · rename_i hE; rw [hExit] at hE; cases hE
          intro v
          rw [hStageSucc]
          by_cases hlast : v.val < bev.fe.np + (ev.ordBefore m).length
          · have h1 := Defeq.wk (extMap P b syn bev (teleAt ev.Φ g)) (hSubM ⟨v.val, hlast⟩)
            have hL : (toPubPrefix (ζ := P.ζ.snoc (.inductive (blockSig P b syn bev))) (ℓ := syn.universes.length) ev m (Nat.le_of_succ_le hm) ⟨v.val, hlast⟩).wk =
                toPubPrefix (ζ := P.ζ.snoc (.inductive (blockSig P b syn bev))) (ℓ := syn.universes.length) ev (m + 1) hm v :=
              toPubPrefix_wk_succ ev m hm ⟨v.val, hlast⟩ v rfl
            have hR : ((((ordCtx P ev m (Nat.le_of_succ_le hm)).map stepSig).get ⟨v.val, hlast⟩).subst
                  (toPubPrefix ev m (Nat.le_of_succ_le hm))).wk =
                (((ordCtx P ev (m + 1) hm).map stepSig).get v).subst (toPubPrefix ev (m + 1) hm) := by
              have hmapCast : ∀ {n₁ n₂ : Nat} (hn : n₁ = n₂) (G : Ctx P.ζ syn.universes.length 0 n₁),
                  Ctx.map stepSig (G.castEnd hn) = (Ctx.map stepSig G).castEnd hn := by
                intro _ _ hn _; subst hn; rfl
              have hgetCast : ∀ {n₁ n₂ : Nat} (hn : n₁ = n₂) (G : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length 0 n₁) (w : Var n₂),
                  Ctx.get w (G.castEnd hn) = (Ctx.get (w.cast hn.symm) G).rename (Fin.cast hn) := by
                intro _ _ hn _ _; subst hn; exact (Expr.rename_id _).symm
              rw [hordSucc, hmapCast, hgetCast]
              have hwCast : v.cast (congrArg (bev.fe.np + ·) hlen.symm).symm = (⟨v.val, hlast⟩ : Var _).castSucc := Fin.ext rfl
              rw [hwCast]
              change _ = (((((ordCtx P ev m (Nat.le_of_succ_le hm)).map stepSig).snoc _).get
                (⟨v.val, hlast⟩ : Var _).castSucc).rename _).subst _
              rw [Ctx.get_castSucc, Expr.rename_subst, Expr.wk, Expr.wkFrom, Expr.wk, Expr.wkFrom,
                Expr.rename_subst, Expr.subst_rename]
              congr 1; funext u
              exact toPubPrefix_wk_succ ev m hm u _ (congrArg Fin.val (Ren.wkFrom_of_lt u u.isLt)).symm
            rw [hL, hR] at h1; exact h1
          · have hvEq : v.val = bev.fe.np + (ev.ordBefore m).length := by omega
            have hL : toPubPrefix (ζ := P.ζ.snoc (.inductive (blockSig P b syn bev))) (ℓ := syn.universes.length) ev (m + 1) hm v =
                .var (Fin.last (bev.fe.np + m)) := by
              have hnotp : ¬ (v.val < bev.fe.np) := by omega
              simp only [toPubPrefix, hnotp, ↓reduceDIte]
              have hf : v.val - bev.fe.np = (ev.ordBefore m).length := by omega
              have hlt1 : v.val - bev.fe.np < (ev.ordBefore (m + 1)).length := by omega
              have hEq1 := (ordBefore_getElem_eq_ordFields ev (m + 1) (v.val - bev.fe.np) hlt1).1
              have hEq2 : ev.ordFields[(ev.ordBefore m).length]'(ev.ordBefore_lt_ordFields g hordG) = g :=
                ev.ordFields_get_ordBefore g hordG
              have hval : ((ev.ordBefore (m + 1))[v.val - bev.fe.np]'hlt1).val = m := by
                rw [← hEq1]; simp only [hf]; exact congrArg Fin.val hEq2
              exact congrArg Expr.var (Fin.ext (by simp [hval]))
            have hR : (((ordCtx P ev (m + 1) hm).map stepSig).get v).subst (toPubPrefix ev (m + 1) hm) =
                (((collapseExpr P ev m (Nat.le_of_succ_le hm) O).map stepSig).subst
                  (toPubPrefix ev m (Nat.le_of_succ_le hm))).wk := by
              have hmapCast : ∀ {n₁ n₂ : Nat} (hn : n₁ = n₂) (G : Ctx P.ζ syn.universes.length 0 n₁),
                  Ctx.map stepSig (G.castEnd hn) = (Ctx.map stepSig G).castEnd hn := by
                intro _ _ hn _; subst hn; rfl
              have hgetCast : ∀ {n₁ n₂ : Nat} (hn : n₁ = n₂) (G : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length 0 n₁) (w : Var n₂),
                  Ctx.get w (G.castEnd hn) = (Ctx.get (w.cast hn.symm) G).rename (Fin.cast hn) := by
                intro _ _ hn _ _; subst hn; exact (Expr.rename_id _).symm
              rw [hordSucc, hmapCast, hgetCast]
              have hwLast : v.cast (congrArg (bev.fe.np + ·) hlen.symm).symm = Fin.last (bev.fe.np + (ev.ordBefore m).length) :=
                Fin.ext (by simp [hvEq])
              rw [hwLast]
              change (((((ordCtx P ev m (Nat.le_of_succ_le hm)).map stepSig).snoc _).get (Fin.last _)).rename _).subst _ = _
              rw [Ctx.get_last, Expr.rename_subst, Expr.wk, Expr.wkFrom, Expr.wk, Expr.wkFrom,
                Expr.rename_subst, Expr.subst_rename]
              congr 1; funext u
              refine (toPubPrefix_wk_succ ev m hm u _ ?_).symm
              exact (congrArg Fin.val (Ren.wkFrom_of_lt u u.isLt)).symm
            rw [hL, hR]
            have hvar : E₁[(stagePref m (Nat.le_of_succ_le hm)).snoc (extMap P b syn bev (teleAt ev.Φ g))] ⊢
                .var (Fin.last (bev.fe.np + m)) : (extMap P b syn bev (teleAt ev.Φ g)).wk := by
              have hv := (hStageSucc ▸ hStagePrefWF (m + 1) hm).var (Fin.last (bev.fe.np + m))
              rwa [Ctx.get_last] at hv
            have hConvWk : E₁[(stagePref m (Nat.le_of_succ_le hm)).snoc (extMap P b syn bev (teleAt ev.Φ g))] ⊢
                (extMap P b syn bev (teleAt ev.Φ g)).wk ≡
                (((collapseExpr P ev m (Nat.le_of_succ_le hm) O).map stepSig).subst
                  (toPubPrefix ev m (Nat.le_of_succ_le hm))).wk typ := by
              have hgoWk : ∀ {A B}, (E₁[stagePref m (Nat.le_of_succ_le hm)] ⊢ A ≡ B typ) →
                  E₁[(stagePref m (Nat.le_of_succ_le hm)).snoc (extMap P b syn bev (teleAt ev.Φ g))] ⊢ A.wk ≡ B.wk typ := by
                intro A B h; induction h with
                | single h => obtain ⟨u, hd⟩ := h; exact .single ⟨u, hd.wk _⟩
                | tail _ h ih => obtain ⟨u, hd⟩ := h; exact .tail ih ⟨u, hd.wk _⟩
              exact hgoWk hConvG
            exact typeEqR_retype hConvWk hvar
        · by_cases hlt : g'.val < m
          · exact hConvM g' hlt hord'
          · have hEq : g' = g := Fin.ext (by change g'.val = m; omega)
            subst hEq
            have hvalEq : ev.ordValAux g hord' = O := by
              unfold CtorEv.ordValAux
              split
              · rename_i O' hconv' hE; rw [hExit] at hE; cases hE; rfl
              · rename_i hE; rw [hExit] at hE; cases hE
            rw [hvalEq]; exact hConvG

private def primRecPosExpr (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length)
    (r : Fin (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).recFields.length) :
    Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length
      (bev.fe.np + ((bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).ordBefore
        ((bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).recFields[r]).val).length) :=
  let I := blockOf P b syn bev
  let E₁ := P.E.snoc (.inductive I)
  let stepSig : P.ζ ⟶ P.ζ.snoc (.inductive (blockSig P b syn bev)) := .step .refl
  let ev := bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))
  let g := ev.recFields[r]
  let arityR := ev.recArity r
  let t' := ev.recTargetFin r
  let Δpos : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length
      (bev.fe.np + (ev.ordBefore g.val).length) (bev.fe.np + (ev.ordBefore g.val).length + arityR) :=
    (collapseTele P ev g.val g.isLt.le (ev.recTele r)).map stepSig
  let κpos : Fin ((blockSig P b syn bev).allNindices (toSortIdx b.types.length syn.registry.length t')) →
      Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length
        (bev.fe.np + (ev.ordBefore g.val).length + arityR) := fun i =>
    let κ_i := ev.recIndices r (i.cast (blockSig_allNindices_toSortIdx P b syn bev t'))
    ((axMap Sigs.Prefix.refl (collapseTerm P bev.fe) κ_i).subst
      ((collapseSubst P ev g.val g.isLt.le).liftN arityR)).map stepSig
  let psPos : Fin (blockSig P b syn bev).nparams →
      Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length
        (bev.fe.np + (ev.ordBefore g.val).length + arityR) :=
    fun q => .var ⟨q.val, Nat.lt_of_lt_of_le q.isLt (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))⟩
  Δpos.pi ((E₁.get .here).block.sortType .here (toSortIdx b.types.length syn.registry.length t')
    Level.param psPos κpos)

/-- Substitution into a telescope acts on each entry under its preceding binders. -/
theorem teleAt_substN {ζ : Sigs} {ℓ a b n : Nat} (σ : Subst ζ ℓ a b)
    (Δ : Ctx ζ ℓ a (a + n)) (i : Fin n) :
    teleAt (Ctx.substN σ n Δ) i = (teleAt Δ i).subst (σ.liftN i.val) := by
  rw [teleTake_entry, teleTake_entry]
  have hgo : ∀ (k : Nat) (Φ : Ctx ζ ℓ a (a + k)) (j : Fin k),
      (Ctx.substN σ k Φ).entry (Nat.le_add_right b j.val) (Nat.add_lt_add_left j.isLt b) =
        (Φ.entry (Nat.le_add_right a j.val) (Nat.add_lt_add_left j.isLt a)).subst (σ.liftN j.val) := by
    intro k; induction k with
    | zero => intro _ j; exact j.elim0
    | succ k ihk =>
      intro Φ j
      cases Φ with | snoc Φ₀ A =>
      cases j using Fin.lastCases with
      | last =>
        simp only [Ctx.substN, Ctx.entry, Fin.val_last,
          show b + k = b.add k from rfl, show a + k = a.add k from rfl, ↓reduceDIte]
      | cast j' =>
        simp only [Ctx.substN, Ctx.entry, Fin.val_castSucc,
          show ¬ (b + j'.val = b.add k) by change ¬ (b + j'.val = b + k); omega,
          show ¬ (a + j'.val = a.add k) by change ¬ (a + j'.val = a + k); omega, ↓reduceDIte]
        exact ihk Φ₀ j'
  exact hgo n Δ i

/-- Taking a telescope prefix commutes with substitution. -/
theorem teleTake_substN {ζ : Sigs} {ℓ a b n : Nat} (σ : Subst ζ ℓ a b)
    (Δ : Ctx ζ ℓ a (a + n)) (k : Nat) (hk : k ≤ n) :
    teleTake (Ctx.substN σ n Δ) k hk = Ctx.substN σ k (teleTake Δ k hk) := by
  induction k with
  | zero => rw [teleTake_zero, teleTake_zero]; rfl
  | succ k ih =>
    rw [teleTake_succ _ ⟨k, hk⟩, teleTake_succ _ ⟨k, hk⟩, Ctx.substN, ih (Nat.le_of_succ_le hk), teleAt_substN]

private theorem toPubPrefix_of_lt {ζ : Sigs} {ζ₀ : Sigs} {E₀ : Env ζ₀} {ℓ ℓ₀ p r : Nat}
    {fe : FormerEv E₀ ℓ₀ (p + r)} {j : Fin (p + r)} (ev : CtorEv fe j) (m : Nat) (hm : m ≤ ev.nf)
    (v : Var (fe.np + (ev.ordBefore m).length)) (h : v.val < fe.np) :
    toPubPrefix (ζ := ζ) (ℓ := ℓ) ev m hm v = .var ⟨v.val, by omega⟩ := by
  dsimp only [toPubPrefix]; rw [dite_eq_left h]

/-- The syntactic recursive exit and its `Reads` facts for the recursive field `r`. -/
private theorem prim_recExitMatch (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length)
    (r : Fin (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).recFields.length) :
    let j := Fin.castAdd syn.registry.length s
    let cExp := c.cast (bev.dims_prim_ctors s)
    let ev := bev.ctor j cExp
    let g := ev.recFields[r]
    let arityR := ev.recArity r
    let t' := ev.recTargetFin r
    ∃ tSyn idxSyn,
      syn.exits j cExp ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩ = .recursive tSyn idxSyn ∧
      (syn.args j cExp ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩).length = arityR ∧
      (match tSyn with | .inl s₀ => s₀.val | .inr a₀ => b.types.length + a₀.val) = t'.val ∧
      (∀ (i : Fin arityR) (hi : i.val < (syn.args j cExp ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩).length),
        Reads bev.fe.expEnv .all
          (expAxRoles P bev.fe bev.primNames_nodup bev.priv bev.priv_inj bev.priv_fresh bev.names_fresh)
          syn.universes bev.universes_nodup
          (LocalContext.ofCtx (bev.fe.paramsUp (b.types.length + syn.registry.length) ++
            teleTake ev.Φ g.val g.isLt.le ++ teleTake (ev.recTele r) i.val i.isLt.le))
          (localMapT (syn.P.map Prod.fst ++ ((syn.fields j cExp).take g.val).map Prod.fst ++
            ((syn.args j cExp ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩).take i.val).map Prod.fst)
            (bev.fe.np + g.val + i.val))
          (OpenTerm.close bev.priv ((syn.args j cExp ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩)[i.val]'hi).2)
          (teleAt (ev.recTele r) i)) ∧
      (∀ (i : Fin (bev.fe.nidx t')) (hi : i.val < idxSyn.length),
        Reads bev.fe.expEnv .all
          (expAxRoles P bev.fe bev.primNames_nodup bev.priv bev.priv_inj bev.priv_fresh bev.names_fresh)
          syn.universes bev.universes_nodup
          (LocalContext.ofCtx (bev.fe.paramsUp (b.types.length + syn.registry.length) ++
            teleTake ev.Φ g.val g.isLt.le ++ ev.recTele r))
          (localMapT (syn.P.map Prod.fst ++ ((syn.fields j cExp).take g.val).map Prod.fst ++
            (syn.args j cExp ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩).map Prod.fst)
            (bev.fe.np + g.val + arityR))
          (OpenTerm.close bev.priv (idxSyn[i.val]'hi)) (ev.recIndices r i)) := by
  intro j cExp ev g arityR t'
  have hrecG : ev.isRec g = true := ev.recFields_get_isRec r
  have hExRead := bev.reads.2.2.1 j cExp ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩
  dsimp only at hExRead
  cases hs : syn.exits j cExp ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩ with
  | ordinary =>
    rw [hs] at hExRead
    cases he : ev.exit g with
    | ordinary _ _ => simp [CtorEv.isRec, he] at hrecG
    | recursive _ _ _ _ _ _ => simp [ev, he] at hExRead
  | recursive tSyn idxSyn =>
    rw [hs] at hExRead
    cases he : ev.exit g with
    | ordinary _ _ => simp [CtorEv.isRec, he] at hrecG
    | recursive a0 Δ0 t0 κ0 _ _ =>
      simp only [ev, he] at hExRead
      have h1 : arityR = a0 := by
        dsimp only [arityR, CtorEv.recArity, CtorEv.recExit, CtorEv.recExitAux, g]
        split
        · rename_i hE; rw [he] at hE; cases hE
        · rename_i a1 Δ1 t1 κ1 _ _ hE; rw [he] at hE; cases hE; rfl
      have h2 : t' = t0 := by
        dsimp only [t', CtorEv.recTargetFin, CtorEv.recExit, CtorEv.recExitAux, g]
        split
        · rename_i hE; rw [he] at hE; cases hE
        · rename_i a1 Δ1 t1 κ1 _ _ hE; rw [he] at hE; cases hE; rfl
      have h3 : HEq (ev.recTele r) Δ0 := by
        dsimp only [CtorEv.recTele, CtorEv.recExit, CtorEv.recExitAux, g]
        split
        · rename_i hE; rw [he] at hE; cases hE
        · rename_i a1 Δ1 t1 κ1 _ _ hE; rw [he] at hE; cases hE; rfl
      have h4 : HEq (ev.recIndices r) κ0 := by
        dsimp only [CtorEv.recIndices, CtorEv.recExit, CtorEv.recExitAux, g]
        split
        · rename_i hE; rw [he] at hE; cases hE
        · rename_i a1 Δ1 t1 κ1 _ _ hE; rw [he] at hE; cases hE; rfl
      subst h1; subst h2; cases h3; cases h4
      exact ⟨tSyn, idxSyn, rfl, hExRead.1, hExRead.2.1, fun i hi => (hExRead.2.2.1 i hi).1,
        fun i hi => (hExRead.2.2.2 i hi).1⟩

/-- The recursive field telescope of `r`: `CtxEquiv` with its collapsed image and the lifted prefix substitution. -/
private theorem prim_recPhase_tele (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length)
    (r : Fin (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).recFields.length) :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let stepSig : P.ζ ⟶ P.ζ.snoc (.inductive (blockSig P b syn bev)) := .step .refl
    let stagePref := primStagePref P b syn bev s c
    let j := Fin.castAdd syn.registry.length s
    let cExp := c.cast (bev.dims_prim_ctors s)
    let ev := bev.ctor j cExp
    let g := ev.recFields[r]
    let arityR := ev.recArity r
    let Δpos : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length
        (bev.fe.np + (ev.ordBefore g.val).length) (bev.fe.np + (ev.ordBefore g.val).length + arityR) :=
      (collapseTele P ev g.val g.isLt.le (ev.recTele r)).map stepSig
    ∀ (k : Nat) (hk : k ≤ arityR),
      CtxEquiv E₁ (stagePref g.val g.isLt.le ++ teleTake (extMapCtx P b syn bev (ev.recTele r)) k hk)
        (stagePref g.val g.isLt.le ++ Ctx.substN (toPubPrefix ev g.val g.isLt.le) k (teleTake Δpos k hk)) ∧
      (E₁[stagePref g.val g.isLt.le ++ teleTake (extMapCtx P b syn bev (ev.recTele r)) k hk] ⊢
        (toPubPrefix ev g.val g.isLt.le).liftN k ⊣
        (ordCtx P ev g.val g.isLt.le ++ teleTake (collapseTele P ev g.val g.isLt.le (ev.recTele r)) k hk).map stepSig) := by
  intro I E₁ stepSig stagePref j cExp ev g arityR Δpos
  have hStagePrefEq := primStagePref_eq P b syn bev s c
  have hStagePrefWF := primStagePref_wf P b syn bev hlay s c
  have hE₁ : EnvWF E₁ := blockOf_envWF P b syn bev hlay
  have hrecG : ev.isRec g = true := ev.recFields_get_isRec r
  have hΔ := (recExit_spec ev g hrecG).1
  have hWalk := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j cExp
    ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩
  obtain ⟨_, _, _, hArgsLen, _, hArgsRd, _⟩ := prim_recExitMatch P b syn bev s c r
  have hArgsLen' : (syn.args j cExp ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩).length = arityR := hArgsLen
  have hArgsCl := (fieldWalk_closedAt P b syn hlay j cExp ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩).1
  have hArgsAv := (primary_fieldWalk_avoidsPriv_args_tail P b syn bev hlay s c
    ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩).1
  have hSubG := (prim_ordPhase P b syn bev hlay s c g.val g.isLt.le).1
  intro k; induction k with
  | zero =>
    intro hk
    refine ⟨?_, ?_⟩
    · rw [teleTake_zero, teleTake_zero]; exact ctxEquiv_refl (hStagePrefWF g.val g.isLt.le)
    · rw [teleTake_zero, teleTake_zero]; exact hSubG
  | succ k ihk =>
    intro hk
    have ⟨hCtxK, hSubK⟩ := ihk (Nat.le_of_succ_le hk)
    let i : Fin arityR := ⟨k, hk⟩
    have hiArgs : k < (syn.args j cExp ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩).length := by
      rw [hArgsLen']; exact hk
    let tA : OpenTerm := ((syn.args j cExp ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩)[k]'hiArgs).2
    have htA_cl : (OpenTerm.close bev.priv tA).ClosedAt 0 :=
      openTerm_close_closedAt bev.priv (hArgsCl _ (List.getElem_mem hiArgs))
    have htA_avP : tA.AvoidsPriv bev.priv := hArgsAv _ (List.getElem_mem hiArgs)
    have ⟨htA_men, htA_indep⟩ := openTerm_fieldWalk_avoid_indep hWalk.1 _ (List.getElem_mem hiArgs)
    have htA_av := avoidsPriv_close_avoidsNames P b syn bev tA htA_avP htA_men
    have hNdK : (syn.P.map Prod.fst ++ ((syn.fields j cExp).take g.val).map Prod.fst ++
        ((syn.args j cExp ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩).take k).map Prod.fst).Nodup := by
      have hNdFull := hWalk.2.2.1
      have hsub : (syn.P.map Prod.fst ++ ((syn.fields j cExp).take g.val).map Prod.fst ++
          ((syn.args j cExp ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩).take k).map Prod.fst).Sublist
          (syn.P.map Prod.fst ++ ((syn.fields j cExp).take g.val).map Prod.fst ++
            (syn.args j cExp ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩).map Prod.fst) :=
        List.Sublist.append (List.Sublist.refl _) ((List.take_sublist k _).map _)
      exact hNdFull.sublist hsub
    have ⟨hFrCol, hPhiEq⟩ := ordLocalMap_spec P b syn bev hlay g.val g.isLt.le k
      (((syn.args j cExp ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩).take k).map Prod.fst)
      tA hNdK htA_indep
    have hΔK_wf : TeleWF bev.fe.expEnv (fun _ => True)
        (bev.fe.paramsUp (b.types.length + syn.registry.length) ++ teleTake ev.Φ g.val g.isLt.le)
        (teleTake (ev.recTele r) k (Nat.le_of_succ_le hk)) :=
      teleWF_teleTake hΔ k (Nat.le_of_succ_le hk)
    have hAtTy : ∃ uA, bev.fe.expEnv[bev.fe.paramsUp (b.types.length + syn.registry.length) ++
        teleTake ev.Φ g.val g.isLt.le ++ teleTake (ev.recTele r) k (Nat.le_of_succ_le hk)] ⊢
        teleAt (ev.recTele r) i : .sort uA := teleWF_teleAt hΔ i
    obtain ⟨uA, huA⟩ := hAtTy
    have hΓK_eq : stagePref g.val g.isLt.le ++ teleTake (extMapCtx P b syn bev (ev.recTele r)) k (Nat.le_of_succ_le hk) =
        extMapCtx P b syn bev (bev.fe.paramsUp (b.types.length + syn.registry.length) ++
          teleTake ev.Φ g.val g.isLt.le ++ teleTake (ev.recTele r) k (Nat.le_of_succ_le hk)) := by
      dsimp only [stagePref]; rw [hStagePrefEq g.val g.isLt.le]; unfold extMapCtx; rw [← axMapCtx_teleTake, ← axMapCtx_append]
    have hΓK_wf : E₁[stagePref g.val g.isLt.le ++ teleTake (extMapCtx P b syn bev (ev.recTele r)) k (Nat.le_of_succ_le hk)] ⊢ ok := by
      rw [hΓK_eq]
      have h1 := hΔK_wf.appendCtxWF (ev.ctxWF_prefix g.val g.isLt.le)
      have h2 := (teleWFR_mono (K₂ := .all) (fun _ _ _ => trivial) (extMap_teleWF P b syn bev hlay (ctxWF_to_teleWF h1))).appendCtxWF .nil
      simpa [extMapCtx, axMapCtx, Tele.nil_append, CtorEv.recTele, CtorEv.recExit, g] using h2
    have hColTake : collapseTele P ev g.val g.isLt.le (teleTake (ev.recTele r) k (Nat.le_of_succ_le hk)) =
        teleTake (collapseTele P ev g.val g.isLt.le (ev.recTele r)) k (Nat.le_of_succ_le hk) := by
      unfold collapseTele
      rw [axMapCtx_teleTake, teleTake_substN]
    have hCleanA := clean_extMap_eq_collapse P b syn bev hlay g.val g.isLt.le
      (d := 0) (k := k) (Δ := teleTake (ev.recTele r) k (Nat.le_of_succ_le hk))
      (Γ := stagePref g.val g.isLt.le ++ teleTake (extMapCtx P b syn bev (ev.recTele r)) k (Nat.le_of_succ_le hk))
      (ρ_exp := Subst.id) (σ_col := (toPubPrefix ev g.val g.isLt.le).liftN k)
      (φ₁ := localMapT (syn.P.map Prod.fst ++ ((syn.fields j cExp).take g.val).map Prod.fst ++
        ((syn.args j cExp ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩).take k).map Prod.fst) (bev.fe.np + g.val + k))
      (φ₂ := ordLocalMap ev g.val g.isLt.le k (syn.P.map Prod.fst ++ ((syn.fields j cExp).take g.val).map Prod.fst ++
        ((syn.args j cExp ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩).take k).map Prod.fst))
      (t := OpenTerm.close bev.priv tA) (e := teleAt (ev.recTele r) i) (T := .sort uA)
      hE₁ hΓK_wf hΔK_wf
      (by rw [← hΓK_eq]; exact SubstWF.id hΓK_wf)
      (by rw [hColTake]; exact hSubK)
      (fun _ hi => absurd hi (Nat.not_lt_zero _)) (fun _ hi => absurd hi (Nat.not_lt_zero _))
      htA_cl hFrCol (fun x v₁ v₂ h1 h2 => Or.inl (hPhiEq x v₁ v₂ h1 h2)) htA_av
      (hArgsRd i hiArgs) huA
    rw [Expr.subst_id, Expr.subst_id] at hCleanA
    -- `hCleanA` gives `extMap (teleAt (ev.recTele r) i) ≡ (teleAt Δpos i).subst ((toPubPrefix g).liftN k) : .sort uA`!
    have hAtΔpos : teleAt Δpos i =
        ((axMap Sigs.Prefix.refl (collapseTerm P bev.fe) (teleAt (ev.recTele r) i)).subst
          ((collapseSubst P ev g.val g.isLt.le).liftN k)).map stepSig := by
      dsimp only [Δpos]
      rw [← teleAt_map, collapseTele]
      have h1 : teleAt (Ctx.substN (collapseSubst P ev g.val g.isLt.le) arityR
          (axMapCtx Sigs.Prefix.refl (collapseTerm P bev.fe) (ev.recTele r))) i =
          (teleAt (axMapCtx Sigs.Prefix.refl (collapseTerm P bev.fe) (ev.recTele r)) i).subst
            ((collapseSubst P ev g.val g.isLt.le).liftN k) :=
        teleAt_substN _ _ i
      rw [h1, axMapCtx_teleAt]
    have hSucc1 : teleTake (extMapCtx P b syn bev (ev.recTele r)) (k + 1) hk =
        (teleTake (extMapCtx P b syn bev (ev.recTele r)) k (Nat.le_of_succ_le hk)).snoc
          (extMap P b syn bev (teleAt (ev.recTele r) i)) := by
      rw [teleTake_succ _ i]; unfold extMap extMapCtx; rw [axMapCtx_teleAt]
    have hSucc2 : Ctx.substN (toPubPrefix ev g.val g.isLt.le) (k + 1) (teleTake Δpos (k + 1) hk) =
        (Ctx.substN (toPubPrefix ev g.val g.isLt.le) k (teleTake Δpos k (Nat.le_of_succ_le hk))).snoc
          ((teleAt Δpos i).subst ((toPubPrefix ev g.val g.isLt.le).liftN k)) := by
      rw [teleTake_succ Δpos i]; rfl
    have hSucc3 : (ordCtx P ev g.val g.isLt.le ++ teleTake (collapseTele P ev g.val g.isLt.le (ev.recTele r)) (k + 1) hk).map stepSig =
        ((ordCtx P ev g.val g.isLt.le ++ teleTake (collapseTele P ev g.val g.isLt.le (ev.recTele r)) k (Nat.le_of_succ_le hk)).map stepSig).snoc
          (teleAt Δpos i) := by
      rw [teleTake_succ _ i, Tele.append_snoc]
      change ((ordCtx P ev g.val g.isLt.le ++ teleTake (collapseTele P ev g.val g.isLt.le (ev.recTele r)) k (Nat.le_of_succ_le hk)).map stepSig).snoc
        ((teleAt (collapseTele P ev g.val g.isLt.le (ev.recTele r)) i).map stepSig) = _
      rw [teleAt_map]
    rw [hSucc1, hSucc2, hSucc3]
    refine ⟨.snoc hCtxK (.single ⟨uA, by rwa [hAtΔpos]⟩), ?_⟩
    have hliftSucc : ((toPubPrefix (ζ := P.ζ.snoc (.inductive (blockSig P b syn bev))) (ℓ := syn.universes.length) ev g.val g.isLt.le).liftN (k + 1)) =
        ((toPubPrefix ev g.val g.isLt.le).liftN k).lift := rfl
    intro v; cases v using Fin.lastCases with
    | last =>
      have hwf1 : E₁[(stagePref g.val g.isLt.le ++ teleTake (extMapCtx P b syn bev (ev.recTele r)) k (Nat.le_of_succ_le hk)).snoc
          (extMap P b syn bev (teleAt (ev.recTele r) i))] ⊢ ok :=
        hΓK_wf.snoc ⟨uA, hCleanA.left⟩
      have hvLast := hwf1.var (Fin.last _)
      rw [Ctx.get_last] at hvLast
      have hlastVal : ((toPubPrefix (ζ := P.ζ.snoc (.inductive (blockSig P b syn bev))) (ℓ := syn.universes.length) ev g.val g.isLt.le).liftN (k + 1)) (Fin.last _) = .var (Fin.last _) := by
        rw [hliftSucc]; exact Subst.lift_last _
      rw [hlastVal, Ctx.get_last, hliftSucc, Expr.wk_subst_lift]
      have hCleanA' : E₁[stagePref g.val g.isLt.le ++ teleTake (extMapCtx P b syn bev (ev.recTele r)) k (Nat.le_of_succ_le hk)] ⊢
          extMap P b syn bev (teleAt (ev.recTele r) i) ≡
          (teleAt Δpos i).subst ((toPubPrefix ev g.val g.isLt.le).liftN k) : .sort uA := by
        rwa [← hAtΔpos] at hCleanA
      have hAtWk := Defeq.wk (extMap P b syn bev (teleAt (ev.recTele r) i)) hCleanA'
      exact Defeq.defeqDF hAtWk hvLast
    | cast v =>
      have hcastVal : ((toPubPrefix (ζ := P.ζ.snoc (.inductive (blockSig P b syn bev))) (ℓ := syn.universes.length) ev g.val g.isLt.le).liftN (k + 1)) v.castSucc =
          (((toPubPrefix ev g.val g.isLt.le).liftN k) v).wk := by
        rw [hliftSucc]; exact Subst.lift_castSucc _ _
      rw [hcastVal, Ctx.get_castSucc, hliftSucc, Expr.wk_subst_lift]
      exact Defeq.wk _ (hSubK v)

/-- Congruence of the recursive target sort under `(toPubPrefix g).liftN arityR`, given the index-substitution conversions. -/
private theorem prim_recPhase_sortCongr (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length)
    (r : Fin (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).recFields.length) :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let stepSig : P.ζ ⟶ P.ζ.snoc (.inductive (blockSig P b syn bev)) := .step .refl
    let stagePref := primStagePref P b syn bev s c
    let j := Fin.castAdd syn.registry.length s
    let cExp := c.cast (bev.dims_prim_ctors s)
    let ev := bev.ctor j cExp
    let g := ev.recFields[r]
    let arityR := ev.recArity r
    let t' := ev.recTargetFin r
    let psPos : Fin (blockSig P b syn bev).nparams →
        Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length
          (bev.fe.np + (ev.ordBefore g.val).length + arityR) :=
      fun q => .var ⟨q.val, Nat.lt_of_lt_of_le q.isLt (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))⟩
    (E₁[stagePref g.val g.isLt.le ++ extMapCtx P b syn bev (ev.recTele r)] ⊢
      Fin.append (fun q : Fin bev.fe.np => .var ⟨q.val, by omega⟩) (fun i => extMap P b syn bev (ev.recIndices r i)) ⊣
      (bev.fe.params ++ bev.fe.indices t').map stepSig) →
    ∀ (s1 : (blockSig P b syn bev).SortIdx)
      (κ1 : Fin ((blockSig P b syn bev).allNindices s1) → Expr _ _ _)
      (κ2 : Fin ((blockSig P b syn bev).allNindices s1) → Expr _ _ _),
      (∀ i, E₁[stagePref g.val g.isLt.le ++ extMapCtx P b syn bev (ev.recTele r)] ⊢
        κ1 i ≡ (κ2 i).subst ((toPubPrefix ev g.val g.isLt.le).liftN arityR) :
        E₁.allIndexType .here Level.param s1
          (fun q => .var ⟨q.val, Nat.lt_of_lt_of_le q.isLt (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))⟩) κ1 i) →
      E₁[stagePref g.val g.isLt.le ++ extMapCtx P b syn bev (ev.recTele r)] ⊢
        (E₁.get .here).block.sortType .here s1 Level.param
          (fun q => .var ⟨q.val, Nat.lt_of_lt_of_le q.isLt (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))⟩) κ1 ≡
        ((E₁.get .here).block.sortType .here s1 Level.param psPos κ2).subst
          ((toPubPrefix ev g.val g.isLt.le).liftN arityR) : .sort bev.fe.level := by
  intro I E₁ stepSig stagePref j cExp ev g arityR t' psPos hIdxSub_exp
  let preStep : P.E.as ⟶ E₁.as := Env.Prefix.step .refl
  have hParamsEq : (E₁.get .here).block.params = I.params.map stepSig := by
    change (I.map stepSig).params = I.params.map stepSig; rfl
  have hps : ∀ q : Fin (blockSig P b syn bev).nparams,
      E₁[stagePref g.val g.isLt.le ++ extMapCtx P b syn bev (ev.recTele r)] ⊢
        .var ⟨q.val, Nat.lt_of_lt_of_le q.isLt (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))⟩ ≡ (psPos q).subst ((toPubPrefix ev g.val g.isLt.le).liftN arityR) :
        (E₁.get .here).block.paramType Level.param (fun q => .var ⟨q.val, Nat.lt_of_lt_of_le q.isLt (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))⟩) q := by
    intro q
    have hqEq : (psPos q).subst ((toPubPrefix ev g.val g.isLt.le).liftN arityR) = .var ⟨q.val, Nat.lt_of_lt_of_le q.isLt (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))⟩ := by
      have h1 : (⟨q.val, Nat.lt_of_lt_of_le q.isLt (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))⟩ : Var (bev.fe.np + (ev.ordBefore g.val).length + arityR)) =
          (⟨q.val, Nat.lt_of_lt_of_le q.isLt (Nat.le_add_right _ _)⟩ : Var (bev.fe.np + (ev.ordBefore g.val).length)).castAdd arityR := Fin.ext rfl
      change (Expr.var _).subst _ = _
      rw [Expr.subst_var, h1, subst_liftN_castAdd_rename]
      rw [toPubPrefix_of_lt ev _ _ _ q.isLt]; rfl
    rw [hqEq]
    have hget := hIdxSub_exp (Fin.castAdd (bev.fe.nidx t') q)
    simp only [Fin.append_left] at hget
    have htyEq : (((bev.fe.params ++ bev.fe.indices t').map stepSig).get (Fin.castAdd (bev.fe.nidx t') q)).subst
          (Fin.append (fun q : Fin bev.fe.np => .var ⟨q.val, by omega⟩) (fun i => extMap P b syn bev (ev.recIndices r i))) =
        (E₁.get .here).block.paramType Level.param (fun q => .var ⟨q.val, Nat.lt_of_lt_of_le q.isLt (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))⟩) q := by
      have hca : Fin.castAdd (bev.fe.nidx t') q = q.castLE (Nat.le_add_right _ _) := Fin.ext rfl
      rw [Ctx.map_append, hca, ctx_get_append_left]
      simp only [Inductive.paramType, hParamsEq, Ctx.get_eq_entry_rename _ _ q.val q.isLt rfl,
        Expr.rename_rename, Expr.rename_subst, Expr.instL_param]
      congr 1; funext v; simp [Subst.precomp, Ren.comp]
    rwa [htyEq] at hget
  intro s1 κ1 κ2 hIC
  cases s1 with
  | inl s' =>
    have hlvl : (E₁.get .here).block.level = bev.fe.level := rfl
    have hInd := Defeq.indDF hps hIC
    rw [Level.inst_id, hlvl] at hInd
    rw [Inductive.sortType_subst]; exact hInd
  | inr a' =>
    rw [Inductive.sortType_subst]
    have hAuxP : ∀ q, E₁[stagePref g.val g.isLt.le ++ extMapCtx P b syn bev (ev.recTele r)] ⊢
        (E₁.get .here).block.auxParams .here a' Level.param
          (fun q => .var ⟨q.val, Nat.lt_of_lt_of_le q.isLt (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))⟩) q ≡
        (E₁.get .here).block.auxParams .here a' Level.param (fun q => (psPos q).subst ((toPubPrefix ev g.val g.isLt.le).liftN arityR)) q :
        (E₁.get (.there (bev.entry a').η)).block.paramType (bev.entry a').us
          ((E₁.get .here).block.auxParams .here a' Level.param
            (fun q => .var ⟨q.val, Nat.lt_of_lt_of_le q.isLt (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))⟩)) q := by
      intro q
      have hpsEq : (fun q => (psPos q).subst ((toPubPrefix ev g.val g.isLt.le).liftN arityR)) =
          (fun q => .var ⟨q.val, Nat.lt_of_lt_of_le q.isLt (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))⟩) := by
        funext q0
        have h1 : (⟨q0.val, Nat.lt_of_lt_of_le q0.isLt (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))⟩ : Var (bev.fe.np + (ev.ordBefore g.val).length + arityR)) =
            (⟨q0.val, Nat.lt_of_lt_of_le q0.isLt (Nat.le_add_right _ _)⟩ : Var (bev.fe.np + (ev.ordBefore g.val).length)).castAdd arityR := Fin.ext rfl
        change (Expr.var _).subst _ = _
        rw [Expr.subst_var, h1, subst_liftN_castAdd_rename]
        rw [toPubPrefix_of_lt ev _ _ _ q0.isLt]; rfl
      rw [hpsEq]
      have hpa := (auxSort_params_typed P b syn bev a' q).mono (K₂ := .all) (fun _ _ _ => trivial)
      have hwkSub : E₁[stagePref g.val g.isLt.le ++ extMapCtx P b syn bev (ev.recTele r)] ⊢
          (fun q : Fin bev.fe.np => .var ⟨q.val, Nat.lt_of_lt_of_le q.isLt (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))⟩) ⊣
          I.params.map stepSig := by
        intro q0
        have h := hIdxSub_exp (Fin.castAdd (bev.fe.nidx t') q0)
        simp only [Fin.append_left] at h
        have hget : ((bev.fe.params ++ bev.fe.indices t').map stepSig).get (Fin.castAdd (bev.fe.nidx t') q0) =
            ((I.params.map stepSig).get q0).rename (Fin.castAdd (bev.fe.nidx t')) := by
          have hca : Fin.castAdd (bev.fe.nidx t') q0 = q0.castLE (Nat.le_add_right _ _) := Fin.ext rfl
          rw [Ctx.map_append, hca, ctx_get_append_left]; rfl
        rw [hget, Expr.rename_subst] at h
        have hpre : Subst.precomp (Fin.append (fun q : Fin bev.fe.np => .var ⟨q.val, Nat.lt_of_lt_of_le q.isLt (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))⟩)
              (fun i => extMap P b syn bev (ev.recIndices r i))) (Fin.castAdd (bev.fe.nidx t')) =
            (fun q : Fin bev.fe.np => .var ⟨q.val, Nat.lt_of_lt_of_le q.isLt (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))⟩) := by
          funext u; exact Fin.append_left _ _ u
        rwa [hpre] at h
      have hsub := hpa.substitution hwkSub
      have hEq1 : ∀ q' : Fin (bev.entry a').J.nparams,
          (auxParams P b syn bev a' q').subst
            (fun p : Fin bev.fe.np => .var ⟨p.val, Nat.lt_of_lt_of_le p.isLt (Nat.le_trans (Nat.le_add_right bev.fe.np g.val) (Nat.le_add_right (bev.fe.np + g.val) arityR))⟩) =
          (E₁.get .here).block.auxParams .here a' Level.param
            (fun p => .var ⟨p.val, Nat.lt_of_lt_of_le p.isLt (Nat.le_trans (Nat.le_add_right bev.fe.np g.val) (Nat.le_add_right (bev.fe.np + g.val) arityR))⟩) q' := by
        intro q'
        have haux : (((E₁.get .here).block.auxSorts a').params q').instSelf .here = auxParams P b syn bev a' q' :=
          expr_instSelf_liftSelf_here (auxParams P b syn bev a' q')
        dsimp only [Inductive.auxParams]; rw [haux, Expr.instL_param]
      let qJ : Fin (bev.entry a').J.nparams := q
      have hsub' : E₁[stagePref g.val g.isLt.le ++ extMapCtx P b syn bev (ev.recTele r)] ⊢
          (auxParams P b syn bev a' qJ).subst
            (fun p : Fin bev.fe.np => .var ⟨p.val, Nat.lt_of_lt_of_le p.isLt (Nat.le_trans (Nat.le_add_right bev.fe.np g.val) (Nat.le_add_right (bev.fe.np + g.val) arityR))⟩) :
          ((E₁.get (bev.entry a').η.there).block.paramType (bev.entry a').us (auxParams P b syn bev a') qJ).subst
            (fun p : Fin bev.fe.np => .var ⟨p.val, Nat.lt_of_lt_of_le p.isLt (Nat.le_trans (Nat.le_add_right bev.fe.np g.val) (Nat.le_add_right (bev.fe.np + g.val) arityR))⟩) := hsub
      have hpt := Inductive.paramType_subst (I := (E₁.get (bev.entry a').η.there).block)
        (ls := (bev.entry a').us) (ps := auxParams P b syn bev a') (f := qJ)
        (fun p : Fin bev.fe.np => .var ⟨p.val, Nat.lt_of_lt_of_le p.isLt (Nat.le_trans (Nat.le_add_right bev.fe.np g.val) (Nat.le_add_right (bev.fe.np + g.val) arityR))⟩)
      have hEqFun : (fun i : Fin (bev.entry a').J.nparams => (auxParams P b syn bev a' i).subst
            (fun p : Fin bev.fe.np => .var ⟨p.val, Nat.lt_of_lt_of_le p.isLt (Nat.le_trans (Nat.le_add_right bev.fe.np g.val) (Nat.le_add_right (bev.fe.np + g.val) arityR))⟩)) =
          (E₁.get .here).block.auxParams .here a' Level.param
            (fun p => .var ⟨p.val, Nat.lt_of_lt_of_le p.isLt (Nat.le_trans (Nat.le_add_right bev.fe.np g.val) (Nat.le_add_right (bev.fe.np + g.val) arityR))⟩) :=
        funext hEq1
      rw [hpt, hEqFun, hEq1 qJ] at hsub'
      exact hsub'
    have hAuxP' : ∀ q, E₁[stagePref g.val g.isLt.le ++ extMapCtx P b syn bev (ev.recTele r)] ⊢
        (E₁.get .here).block.auxParams .here a' Level.param
          (fun q => .var ⟨q.val, Nat.lt_of_lt_of_le q.isLt (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))⟩) q ≡
        (E₁.get .here).block.auxParams .here a' Level.param (fun q => (psPos q).subst ((toPubPrefix ev g.val g.isLt.le).liftN arityR)) q :
        (E₁.get ((E₁.get .here).block.auxSorts a').head).block.paramType
          ((E₁.get .here).block.auxLevels a' Level.param)
          ((E₁.get .here).block.auxParams .here a' Level.param
            (fun q => .var ⟨q.val, Nat.lt_of_lt_of_le q.isLt (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))⟩)) q := by
      intro q
      have h1 := hAuxP q
      have hlsEq : (E₁.get .here).block.auxLevels a' Level.param = (bev.entry a').us := by
        funext k; exact Level.inst_id _
      rw [hlsEq]; exact h1
    have hauxLvl : (E₁.get ((E₁.get .here).block.auxSorts a').head).block.level{(E₁.get .here).block.auxLevels a' Level.param} = bev.fe.level := by
      have hlsEq : (E₁.get .here).block.auxLevels a' Level.param = (bev.entry a').us := by
        funext k; exact Level.inst_id _
      rw [hlsEq]
      have hblk : (E₁.get (.there (bev.entry a').η)).block = (P.E.get (bev.entry a').η).block.map stepSig :=
        block_map preStep (bev.entry a').η
      change (E₁.get (.there (bev.entry a').η)).block.level{(bev.entry a').us} = bev.fe.level
      rw [hblk]; exact (bev.entry a').level_eq
    have hInd := Defeq.indDF (η := ((E₁.get .here).block.auxSorts a').head)
      (s := ((E₁.get .here).block.auxSorts a').sort)
      (ls := (E₁.get .here).block.auxLevels a' Level.param) hAuxP'
      (fun i => hIC (i.cast ((E₁.get .here).block.auxSorts a').nindices_eq))
    rwa [hauxLvl] at hInd

/-- **Phase 2:** for every recursive field `r : Fin ev.recFields.length`, prove the prefix conversion in `primStagePref g.val _`. -/
private theorem prim_recPhase (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length) :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let j := Fin.castAdd syn.registry.length s
    let cExp := c.cast (bev.dims_prim_ctors s)
    let ev := bev.ctor j cExp
    ∀ (r : Fin ev.recFields.length),
      let g := ev.recFields[r]
      E₁[primStagePref P b syn bev s c g.val g.isLt.le] ⊢
        extMap P b syn bev (teleAt ev.Φ g) ≡
          (primRecPosExpr P b syn bev s c r).subst (toPubPrefix ev g.val g.isLt.le) typ := by
  intro I E₁ j cExp ev
  let stepSig : P.ζ ⟶ P.ζ.snoc (.inductive (blockSig P b syn bev)) := .step .refl
  let stagePref := primStagePref P b syn bev s c
  have hStagePrefEq := primStagePref_eq P b syn bev s c
  have hStagePrefWF := primStagePref_wf P b syn bev hlay s c
  have hE₁ : EnvWF E₁ := blockOf_envWF P b syn bev hlay
  intro r g
  let arityR := ev.recArity r
  let t' := ev.recTargetFin r
  let Δpos : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length
      (bev.fe.np + (ev.ordBefore g.val).length) (bev.fe.np + (ev.ordBefore g.val).length + arityR) :=
    (collapseTele P ev g.val g.isLt.le (ev.recTele r)).map stepSig
  let κpos : Fin ((blockSig P b syn bev).allNindices (toSortIdx b.types.length syn.registry.length t')) →
      Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length
        (bev.fe.np + (ev.ordBefore g.val).length + arityR) := fun i =>
    let κ_i := ev.recIndices r (i.cast (blockSig_allNindices_toSortIdx P b syn bev t'))
    ((axMap Sigs.Prefix.refl (collapseTerm P bev.fe) κ_i).subst
      ((collapseSubst P ev g.val g.isLt.le).liftN arityR)).map stepSig
  let psPos : Fin (blockSig P b syn bev).nparams →
      Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length
        (bev.fe.np + (ev.ordBefore g.val).length + arityR) :=
    fun q => .var ⟨q.val, Nat.lt_of_lt_of_le q.isLt (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))⟩
  change E₁[primStagePref P b syn bev s c g.val g.isLt.le] ⊢
    extMap P b syn bev (teleAt ev.Φ g) ≡
      (Δpos.pi ((E₁.get .here).block.sortType .here (toSortIdx b.types.length syn.registry.length t')
        Level.param psPos κpos)).subst (toPubPrefix ev g.val g.isLt.le) typ
  have hrecG : ev.isRec g = true := ev.recFields_get_isRec r
  have ⟨hΔ, hconv⟩ := recExit_spec ev g hrecG
  have hWalk := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j cExp
    ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩
  have hExitMatch : ∃ tSyn idxSyn,
      syn.exits j cExp ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩ = .recursive tSyn idxSyn ∧
      (syn.args j cExp ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩).length = arityR ∧
      (match tSyn with | .inl s₀ => s₀.val | .inr a₀ => b.types.length + a₀.val) = t'.val ∧
      (∀ (i : Fin arityR) (hi : i.val < (syn.args j cExp ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩).length),
        Reads bev.fe.expEnv .all
          (expAxRoles P bev.fe bev.primNames_nodup bev.priv bev.priv_inj bev.priv_fresh bev.names_fresh)
          syn.universes bev.universes_nodup
          (LocalContext.ofCtx (bev.fe.paramsUp (b.types.length + syn.registry.length) ++
            teleTake ev.Φ g.val g.isLt.le ++ teleTake (ev.recTele r) i.val i.isLt.le))
          (localMapT (syn.P.map Prod.fst ++ ((syn.fields j cExp).take g.val).map Prod.fst ++
            ((syn.args j cExp ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩).take i.val).map Prod.fst)
            (bev.fe.np + g.val + i.val))
          (OpenTerm.close bev.priv ((syn.args j cExp ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩)[i.val]'hi).2)
          (teleAt (ev.recTele r) i)) ∧
      (∀ (i : Fin (bev.fe.nidx t')) (hi : i.val < idxSyn.length),
        Reads bev.fe.expEnv .all
          (expAxRoles P bev.fe bev.primNames_nodup bev.priv bev.priv_inj bev.priv_fresh bev.names_fresh)
          syn.universes bev.universes_nodup
          (LocalContext.ofCtx (bev.fe.paramsUp (b.types.length + syn.registry.length) ++
            teleTake ev.Φ g.val g.isLt.le ++ ev.recTele r))
          (localMapT (syn.P.map Prod.fst ++ ((syn.fields j cExp).take g.val).map Prod.fst ++
            (syn.args j cExp ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩).map Prod.fst)
            (bev.fe.np + g.val + arityR))
          (OpenTerm.close bev.priv (idxSyn[i.val]'hi)) (ev.recIndices r i)) := prim_recExitMatch P b syn bev s c r
  obtain ⟨tSyn, idxSyn, hsRec, _, htSynVal, _, hIdxRd⟩ := hExitMatch
  have hTailCl := (fieldWalk_closedAt P b syn hlay j cExp ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩).2
  have hTailAv := (primary_fieldWalk_avoidsPriv_args_tail P b syn bev hlay s c
    ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩).2
  have hTailExit := hWalk.2.1; rw [hsRec] at hTailExit
  obtain ⟨_, _, hTailSp, hIdxLen, hIdxClean⟩ := hTailExit
  -- Step 2a: `CtxEquiv` of `extMapCtx Δ` with its collapsed image, and `SubstWF` of `(toPubPrefix g).liftN arityR`:
  have hΔstep : ∀ (k : Nat) (hk : k ≤ arityR),
      CtxEquiv E₁ (stagePref g.val g.isLt.le ++ teleTake (extMapCtx P b syn bev (ev.recTele r)) k hk)
        (stagePref g.val g.isLt.le ++ Ctx.substN (toPubPrefix ev g.val g.isLt.le) k (teleTake Δpos k hk)) ∧
      (E₁[stagePref g.val g.isLt.le ++ teleTake (extMapCtx P b syn bev (ev.recTele r)) k hk] ⊢
        (toPubPrefix ev g.val g.isLt.le).liftN k ⊣
        (ordCtx P ev g.val g.isLt.le ++ teleTake (collapseTele P ev g.val g.isLt.le (ev.recTele r)) k hk).map stepSig) := prim_recPhase_tele P b syn bev hlay s c r
  obtain ⟨hCtxΔ, hSubΔ⟩ := hΔstep arityR le_rfl
  rw [teleTake_full, teleTake_full] at hCtxΔ hSubΔ
  have hΓΔ_eq : stagePref g.val g.isLt.le ++ extMapCtx P b syn bev (ev.recTele r) =
      extMapCtx P b syn bev (bev.fe.paramsUp (b.types.length + syn.registry.length) ++
        teleTake ev.Φ g.val g.isLt.le ++ ev.recTele r) := by
    dsimp only [stagePref]; rw [hStagePrefEq g.val g.isLt.le]; unfold extMapCtx; rw [← axMapCtx_append]
  have hΓΔ_wf : E₁[stagePref g.val g.isLt.le ++ extMapCtx P b syn bev (ev.recTele r)] ⊢ ok := by
    rw [hΓΔ_eq]
    have h1 := hΔ.appendCtxWF (ev.ctxWF_prefix g.val g.isLt.le)
    have h2 := (teleWFR_mono (K₂ := .all) (fun _ _ _ => trivial) (extMap_teleWF P b syn bev hlay (ctxWF_to_teleWF h1))).appendCtxWF .nil
    have h3 : E₁[extMapCtx P b syn bev (bev.fe.paramsUp (b.types.length + syn.registry.length) ++
        teleTake ev.Φ g.val g.isLt.le ++ (ev.recExitAux g hrecG).tele)] ⊢ ok := by
      simpa [extMapCtx, axMapCtx, Tele.nil_append] using h2
    exact h3
  -- Step 2b: Convert `extMap (ev.recIndices r i)` to `(κpos i).subst ((toPubPrefix g).liftN arityR)` via `clean_extMap_eq_collapse`!
  have hΓΔ_exp_wf : bev.fe.teleEnv[bev.fe.paramsUp (b.types.length + syn.registry.length) ++
      teleTake ev.Φ g.val g.isLt.le ++ ev.recTele r] ⊢ ok :=
    (bev.fe.exp_to_tele_teleWF hΔ).appendCtxWF (bev.fe.exp_to_tele_ctxWF (ev.ctxWF_prefix g.val g.isLt.le))
  have ⟨uBody, hBody⟩ := pi_body_sort (bev.fe.exp_to_tele hconv.right)
  have ⟨hArgs_tele, _⟩ := famAx_apps_inv P.wf bev.fe hΓΔ_exp_wf t'
    (paramVars bev.fe.np (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))) (ev.recIndices r) hBody
  have hSubNoRec : E₁[stagePref g.val g.isLt.le ++ extMapCtx P b syn bev (ev.recTele r)] ⊢[.noRec]
      Fin.append (fun q : Fin bev.fe.np => .var ⟨q.val, by omega⟩)
        (fun i => extMap P b syn bev (ev.recIndices r i)) ⊣
      Ctx.map stepSig (bev.fe.params ++ bev.fe.indices t') := by
    intro w
    have hw0 := extMap_defeq P b syn bev hlay (bev.fe.tele_to_exp (hArgs_tele w))
    rw [← hΓΔ_eq] at hw0
    have hsubEq : (fun v => extMap P b syn bev (Fin.append (paramVars bev.fe.np (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))) (ev.recIndices r) v)) =
        Fin.append (fun q : Fin bev.fe.np => .var ⟨q.val, by omega⟩)
          (fun i => extMap P b syn bev (ev.recIndices r i)) := by
      funext v; cases v using Fin.addCases with
      | left q => rw [Fin.append_left, Fin.append_left]; rfl
      | right i => rw [Fin.append_right, Fin.append_right]
    have htyEq : extMap P b syn bev ((((bev.fe.params ++ bev.fe.indices t').map
          (famAxPrefix P.ζ syn.universes.length (b.types.length + syn.registry.length))).get w).subst
          (Fin.append (paramVars bev.fe.np (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))) (ev.recIndices r))) =
        (((bev.fe.params ++ bev.fe.indices t').map stepSig).get w).subst
          (Fin.append (fun q : Fin bev.fe.np => .var ⟨q.val, by omega⟩)
            (fun i => extMap P b syn bev (ev.recIndices r i))) := by
      rw [extMap, ← axMap_subst, Ctx.get_map, axMap_of_prefix, ← Ctx.get_map]
      exact congrArg (Expr.subst · _) hsubEq
    have hvEq := congrFun hsubEq w
    rw [hvEq, htyEq] at hw0; exact hw0
  have hCastEq : (fun i : Fin (bev.fe.nidx t') =>
        extMap P b syn bev (ev.recIndices r ((i.cast (blockSig_allNindices_toSortIdx P b syn bev t').symm).cast
          (blockSig_allNindices_toSortIdx P b syn bev t')))) =
      (fun i => extMap P b syn bev (ev.recIndices r i)) := funext fun _ => rfl
  have hIdxSub_exp : E₁[stagePref g.val g.isLt.le ++ extMapCtx P b syn bev (ev.recTele r)] ⊢
      Fin.append (fun q : Fin bev.fe.np => .var ⟨q.val, by omega⟩) (fun i => extMap P b syn bev (ev.recIndices r i)) ⊣
      (bev.fe.params ++ bev.fe.indices t').map stepSig :=
    fun w => (hSubNoRec w).mono (K₂ := .all) (fun _ _ _ => trivial)
  have hIdxConv : ∀ i : Fin ((blockSig P b syn bev).allNindices (toSortIdx b.types.length syn.registry.length t')),
      let i' := i.cast (blockSig_allNindices_toSortIdx P b syn bev t')
      E₁[stagePref g.val g.isLt.le ++ extMapCtx P b syn bev (ev.recTele r)] ⊢
        extMap P b syn bev (ev.recIndices r i') ≡
        (κpos i).subst ((toPubPrefix ev g.val g.isLt.le).liftN arityR) :
        E₁.allIndexType .here Level.param (toSortIdx b.types.length syn.registry.length t')
          (fun q => .var ⟨q.val, by dsimp [blockSig]; omega⟩) (fun k' => extMap P b syn bev (ev.recIndices r (k'.cast (blockSig_allNindices_toSortIdx P b syn bev t')))) i := by
    intro i i'
    have hiLen : i'.val < idxSyn.length := by
      have h1 := i'.isLt; have h2 := bev.dims_idx t'
      have h3 : idxSyn.length = syn.arity t'.val := by
        cases tSyn with
        | inl s₀ => simpa only [← htSynVal] using hIdxLen
        | inr a₀ => simpa only [← htSynVal] using hIdxLen
      rw [h3, ← h2]; exact h1
    let tI : OpenTerm := idxSyn[i'.val]'hiLen
    have hSubArg : tI ∈ (syn.tails j cExp ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩).spine.2 := by
      rw [hTailSp]; exact List.mem_append_right _ (List.getElem_mem hiLen)
    have htI_cl : (OpenTerm.close bev.priv tI).ClosedAt 0 :=
      openTerm_close_closedAt bev.priv ((openTerm_closedAt_spine hTailCl).2 tI hSubArg)
    have htI_avP : tI.AvoidsPriv bev.priv := (avoidsPriv_spine hTailAv).2 tI hSubArg
    have ⟨htI_men, htI_indep⟩ := hIdxClean tI (List.getElem_mem hiLen)
    have htI_av := avoidsPriv_close_avoidsNames P b syn bev tI htI_avP htI_men
    have ⟨hFrCol, hPhiEq⟩ := ordLocalMap_spec P b syn bev hlay g.val g.isLt.le arityR
      ((syn.args j cExp ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩).map Prod.fst)
      tI hWalk.2.2.1 htI_indep
    have hiExpTy := bev.fe.tele_to_exp (hArgs_tele (Fin.natAdd bev.fe.np i'))
    simp only [Fin.append_right] at hiExpTy
    have hCleanI := clean_extMap_eq_collapse P b syn bev hlay g.val g.isLt.le
      (d := 0) (k := arityR) (Δ := ev.recTele r)
      (Γ := stagePref g.val g.isLt.le ++ extMapCtx P b syn bev (ev.recTele r))
      (ρ_exp := Subst.id) (σ_col := (toPubPrefix ev g.val g.isLt.le).liftN arityR)
      (φ₁ := localMapT (syn.P.map Prod.fst ++ ((syn.fields j cExp).take g.val).map Prod.fst ++
        (syn.args j cExp ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩).map Prod.fst) (bev.fe.np + g.val + arityR))
      (φ₂ := ordLocalMap ev g.val g.isLt.le arityR (syn.P.map Prod.fst ++ ((syn.fields j cExp).take g.val).map Prod.fst ++
        (syn.args j cExp ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩).map Prod.fst))
      (t := OpenTerm.close bev.priv tI) (e := ev.recIndices r i')
      (T := (((bev.fe.params ++ bev.fe.indices t').map (famAxPrefix P.ζ syn.universes.length (b.types.length + syn.registry.length))).get
        (Fin.natAdd bev.fe.np i')).subst (Fin.append (paramVars bev.fe.np _) (ev.recIndices r)))
      hE₁ hΓΔ_wf hΔ
      (by rw [← hΓΔ_eq]; exact SubstWF.id hΓΔ_wf)
      hSubΔ (fun _ hi => absurd hi (Nat.not_lt_zero _)) (fun _ hi => absurd hi (Nat.not_lt_zero _))
      htI_cl hFrCol (fun x v₁ v₂ h1 h2 => Or.inl (hPhiEq x v₁ v₂ h1 h2)) htI_av
      (hIdxRd i' hiLen) hiExpTy
    simp only [Expr.subst_id] at hCleanI
    have htyI := allIndexType_of_substWF P b syn bev hlay t'
      (fun q : Fin bev.fe.np => .var ⟨q.val, by omega⟩)
      (fun k' => extMap P b syn bev (ev.recIndices r (k'.cast (blockSig_allNindices_toSortIdx P b syn bev t'))))
      (by rw [hCastEq]; exact hSubNoRec) i
    exact Defeq.retype hE₁ hΓΔ_wf hCleanI (htyI.mono (K₂ := .all) (fun _ _ _ => trivial))
  -- Step 2c: Assemble `extMap (teleAt ev.Φ g) ≡ (Δpos.pi (sortType ...)).subst (toPubPrefix ev g.val _)`!
  have h1 : E₁[stagePref g.val g.isLt.le] ⊢
      extMap P b syn bev (teleAt ev.Φ g) ≡
      (extMapCtx P b syn bev (ev.recTele r)).pi
        (((extTerm P b syn bev t' Level.param).wkClosed).apps
          (Fin.append (fun q : Fin bev.fe.np => .var ⟨q.val, by omega⟩)
            (fun i => extMap P b syn bev (ev.recIndices r i)))) typ := by
    have hconvAt := (ev.ann_conv g).symm.trans hconv
    have hSt := (extMap_typeEq P b syn bev hlay (.single ⟨ev.u g, hconvAt⟩)).mono (K₂ := .all) (fun _ _ _ => trivial)
    rw [← hStagePrefEq g.val g.isLt.le] at hSt
    have hEqR : extMap P b syn bev ((ev.recTele r).pi ((famAxConst P.ζ syn.universes.length (b.types.length + syn.registry.length) t').apps
          (Fin.append (paramVars bev.fe.np (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))) (ev.recIndices r)))) =
        (extMapCtx P b syn bev (ev.recTele r)).pi
          (((extTerm P b syn bev t' Level.param).wkClosed).apps
            (Fin.append (fun q : Fin bev.fe.np => .var ⟨q.val, by omega⟩)
              (fun i => extMap P b syn bev (ev.recIndices r i)))) := by
      rw [extMap, axMap_pi, axMap_apps]
      congr 1; congr 1
      · exact axMap_const_fam stepSig (extTerm P b syn bev) t' Level.param
      · funext v; cases v using Fin.addCases with
        | left q => rw [Fin.append_left, Fin.append_left]; rfl
        | right i => rw [Fin.append_right, Fin.append_right]; rfl
    exact hEqR ▸ hSt
  have hBeta : E₁[stagePref g.val g.isLt.le ++ extMapCtx P b syn bev (ev.recTele r)] ⊢
      (((extTerm P b syn bev t' Level.param).wkClosed).apps
        (Fin.append (fun q : Fin bev.fe.np => .var ⟨q.val, by omega⟩)
          (fun i => extMap P b syn bev (ev.recIndices r i)))) ≡
      (E₁.get .here).block.sortType .here (toSortIdx b.types.length syn.registry.length t')
        Level.param (fun q => .var ⟨q.val, by dsimp [blockSig]; omega⟩)
        (fun i => extMap P b syn bev (ev.recIndices r (i.cast (blockSig_allNindices_toSortIdx P b syn bev t')))) :
      .sort bev.fe.level := by
    have hb := (extTerm_apps_defeqNoRec P b syn bev hlay t'
      (fun q => .var ⟨q.val, by omega⟩)
      (fun i => extMap P b syn bev (ev.recIndices r (i.cast (blockSig_allNindices_toSortIdx P b syn bev t'))))
      (by rw [hCastEq]; exact hSubNoRec)).mono (K₂ := .all) (fun _ _ _ => trivial)
    exact hb
  have hSortCongr : E₁[stagePref g.val g.isLt.le ++ extMapCtx P b syn bev (ev.recTele r)] ⊢
      (E₁.get .here).block.sortType .here (toSortIdx b.types.length syn.registry.length t')
        Level.param (fun q => .var ⟨q.val, by dsimp [blockSig]; omega⟩)
        (fun i => extMap P b syn bev (ev.recIndices r (i.cast (blockSig_allNindices_toSortIdx P b syn bev t')))) ≡
      ((E₁.get .here).block.sortType .here (toSortIdx b.types.length syn.registry.length t')
        Level.param psPos κpos).subst ((toPubPrefix ev g.val g.isLt.le).liftN arityR) :
      .sort bev.fe.level :=
    prim_recPhase_sortCongr P b syn bev s c r hIdxSub_exp (toSortIdx b.types.length syn.registry.length t') _ _ hIdxConv
  have hPi := ctxEquiv_pi_congr hCtxΔ hΓΔ_wf (Relation.TransGen.single ⟨bev.fe.level, hBeta.trans hSortCongr⟩)
  rw [Ctx.pi_subst]
  exact h1.trans hPi

private theorem prim_posGetOrd (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length) :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let stepSig : P.ζ ⟶ P.ζ.snoc (.inductive (blockSig P b syn bev)) := .step .refl
    let ev := bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))
    let arity := (blockSig P b syn bev).allCtorArity (.inl s) c
    ∀ (g : Fin ev.nf) (hordG : ev.isRec g = false) (fPos : Fin arity),
      fPos.val = (ev.ordBefore g.val).length →
      ((E₁.get .here).block.params ++ posFields E₁ .here (.inl s) c).get
          ⟨bev.fe.np + fPos.val, Nat.add_lt_add_left fPos.isLt bev.fe.np⟩ =
        ((collapseExpr P ev g.val g.isLt.le (ev.ordValAux g hordG)).map stepSig).rename
          (fun v : Var (bev.fe.np + (ev.ordBefore g.val).length) =>
            ⟨v.val, Nat.lt_of_lt_of_le v.isLt (Nat.add_le_add_left (Nat.le_trans (ev.ordBefore_le_ordFields g.val) (Nat.le_add_right _ _)) bev.fe.np)⟩) := by
  intro I E₁ stepSig ev arity g hordG fPos hfPosVal
  have hfOrd : fPos.val < ev.ordFields.length := hfPosVal ▸ ev.ordBefore_lt_ordFields g hordG
  have hgEq : g = ev.ordFields[fPos.val]'hfOrd := by
    simpa only [hfPosVal] using (ev.ordFields_get_ordBefore g hordG).symm
  rw [Ctx.get_eq_entry_rename _ _ (bev.fe.np + fPos.val) (Nat.add_lt_add_left fPos.isLt bev.fe.np) rfl,
    Ctx.entry_append_right _ _ (Nat.zero_le _) (Nat.le_add_right bev.fe.np fPos.val) (Nat.add_lt_add_left fPos.isLt bev.fe.np)]
  have hEntryOrd : (posFields E₁ .here (.inl s) c).entry (Nat.le_add_right bev.fe.np fPos.val)
        (Nat.add_lt_add_left fPos.isLt bev.fe.np) =
      (((collapseExpr P ev g.val g.isLt.le (ev.ordValAux g hordG)).rename
        (Fin.cast (congrArg (bev.fe.np + ·) hfPosVal.symm))).map stepSig) := by
    have hcastEnt : ∀ {n₁ n₂ : Nat} (hn : n₁ = n₂)
        (G : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length bev.fe.np n₁)
        (h1 : bev.fe.np ≤ bev.fe.np + fPos.val) (h2 : bev.fe.np + fPos.val < n₂),
        Ctx.entry (G.castEnd hn) h1 h2 = Ctx.entry G h1 (hn ▸ h2) := by intro _ _ hn _ _ _; subst hn; rfl
    simp only [posFields, Env.allFieldTele, Ctor.fieldTele]
    rw [hcastEnt, Ctx.entry_append_left _ _ (Nat.le_add_right _ _) (Nat.add_lt_add_left hfOrd bev.fe.np)]
    have hEnt := Ctor.ordinaryFieldTeleAux_entry ((E₁.get .here).block.ctors s c) .here Level.param .var
      ((blockSig P b syn bev).ctors s c).nfields le_rfl ⟨fPos.val, hfOrd⟩
    have hliftId : Subst.liftN (Expr.var : Subst (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length (blockSig P b syn bev).nparams _) fPos.val = Subst.id := by
      exact subst_liftN_id fPos.val
    rw [Ctor.ordinaryFieldTele, hEnt, hliftId, Expr.instL_param, Expr.subst_id]
    have hblk : (E₁.get .here).block = I.map stepSig := Entry.block_map (.inductive I) stepSig
    rw [hblk]
    simp only [Inductive.map, Ctor.map, Field.map, I, blockOf, CtorEv.ordVal]
    congr 1
    have hdep : ∀ (g1 g2 : Fin ev.nf) (hg : g1 = g2) (h1 : ev.isRec g1 = false) (h2 : ev.isRec g2 = false)
        (hc1 : bev.fe.np + (ev.ordBefore g1.val).length = bev.fe.np + fPos.val)
        (hc2 : bev.fe.np + (ev.ordBefore g2.val).length = bev.fe.np + fPos.val),
        (collapseExpr P ev g1.val g1.isLt.le (ev.ordValAux g1 h1)).rename (Fin.cast hc1) =
        (collapseExpr P ev g2.val g2.isLt.le (ev.ordValAux g2 h2)).rename (Fin.cast hc2) := by
      intro g1 _ hg _ _ _ _; subst hg; rfl
    exact hdep _ _ hgEq.symm _ _ _ _
  rw [hEntryOrd, Expr.map_rename, Expr.rename_rename]; rfl

/-- The instantiated type of a primary constructor's recursive field, as the collapsed telescope's `Π` over
the block sort, renamed into the field context. -/
private theorem prim_posGetRec_inst (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length) :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let ev := bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))
    ∀ (rIdx : Fin ev.recFields.length),
    let stepSig : P.ζ ⟶ P.ζ.snoc (.inductive (blockSig P b syn bev)) := .step .refl
    let g := ev.recFields[rIdx]
    (((E₁.get .here).block.ctors s c).recursive rIdx).instantiatedType (E₁.get .here).block .here Level.param
        (fun i => (Expr.var i).wkN ((blockSig P b syn bev).ctors s c).nfields) Subst.id =
      ((((collapseTele P ev g.val g.isLt.le (ev.recTele rIdx)).map stepSig).pi
        ((E₁.get .here).block.sortType .here (toSortIdx b.types.length syn.registry.length (ev.recTargetFin rIdx))
          Level.param (fun q => .var ⟨q.val, by dsimp [blockSig]; omega⟩)
          (fun i => ((axMap Sigs.Prefix.refl (collapseTerm P bev.fe)
            (ev.recIndices rIdx (i.cast (blockSig_allNindices_toSortIdx P b syn bev _)))).subst
            ((collapseSubst P ev g.val g.isLt.le).liftN (ev.recArity rIdx))).map stepSig))).rename
        (Fin.castLE (Nat.add_le_add_left (ev.ordBefore_le_ordFields g.val) bev.fe.np))) := by
  intro I E₁ ev rIdx stepSig g
  have hblk : (E₁.get .here).block = I.map stepSig := Entry.block_map (.inductive I) stepSig
  simp only [RecField.instantiatedType, RecField.instantiatedTelescope_id, RecField.instantiatedIndices_id,
    Ctx.instL_param, ctx_pi_rename]
  have htele : (((E₁.get .here).block.ctors s c).recursive rIdx).tele =
      Ctx.renameN (Fin.castLE (Nat.add_le_add_left (ev.ordBefore_le_ordFields g.val) bev.fe.np))
        ((collapseTele P ev g.val g.isLt.le (ev.recTele rIdx)).map stepSig) := by
    rw [hblk]; simp only [Inductive.map, Ctor.map, RecField.map, I, blockOf, ctx_map_renameN]; rfl
  have hidxF : ∀ i, ((((E₁.get .here).block.ctors s c).recursive rIdx).indices i).instSelf .here =
      (((axMap Sigs.Prefix.refl (collapseTerm P bev.fe)
        (ev.recIndices rIdx (i.cast (blockSig_allNindices_toSortIdx P b syn bev _)))).subst
        ((collapseSubst P ev g.val g.isLt.le).liftN (ev.recArity rIdx))).map stepSig).rename
        (Ren.liftN (Fin.castLE (Nat.add_le_add_left (ev.ordBefore_le_ordFields g.val) bev.fe.np)) (ev.recArity rIdx)) := by
    intro i; rw [hblk]
    simp only [Inductive.map, Ctor.map, RecField.map, I, blockOf]
    have hstep := expr_instSelf_liftSelf_here (σ := blockSig P b syn bev)
      ((((axMap Sigs.Prefix.refl (collapseTerm P bev.fe)
        (ev.recIndices rIdx (i.cast (blockSig_allNindices_toSortIdx P b syn bev _)))).subst
        ((collapseSubst P ev g.val g.isLt.le).liftN (ev.recArity rIdx))).rename
        (Ren.liftN (Fin.castLE (Nat.add_le_add_left (ev.ordBefore_le_ordFields g.val) bev.fe.np)) (ev.recArity rIdx))).map stepSig)
    simpa only [Expr.map_rename] using hstep
  rw [htele, sortType_rename]; congr 1; congr 1
  · funext q
    have h1 : (⟨q.val, Nat.lt_of_lt_of_le q.isLt (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))⟩ : Var (bev.fe.np + (ev.ordBefore g.val).length + ev.recArity rIdx)) =
        (⟨q.val, Nat.lt_of_lt_of_le q.isLt (Nat.le_add_right _ _)⟩ : Var (bev.fe.np + (ev.ordBefore g.val).length)).castAdd (ev.recArity rIdx) := Fin.ext rfl
    rw [Expr.var_wkN, Expr.var_wkN, h1]
    refine Eq.trans ?_ (congrArg Expr.var (ren_liftN_castAdd_apply _ _ _)).symm
    exact congrArg Expr.var (Fin.ext rfl)
  · funext i; rw [Expr.instL_param]; exact hidxF i


private theorem prim_posGetRec (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length) :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let ev := bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))
    let arity := (blockSig P b syn bev).allCtorArity (.inl s) c
    ∀ (rIdx : Fin ev.recFields.length) (fPos : Fin arity),
      fPos.val = ev.ordFields.length + rIdx.val →
      ((E₁.get .here).block.params ++ posFields E₁ .here (.inl s) c).get
          ⟨bev.fe.np + fPos.val, Nat.add_lt_add_left fPos.isLt bev.fe.np⟩ =
        (primRecPosExpr P b syn bev s c rIdx).rename
          (fun v : Var (bev.fe.np + (ev.ordBefore (ev.recFields[rIdx]).val).length) =>
            ⟨v.val, Nat.lt_of_lt_of_le v.isLt (Nat.add_le_add_left (Nat.le_trans (ev.ordBefore_le_ordFields (ev.recFields[rIdx]).val) (Nat.le_add_right _ _)) bev.fe.np)⟩) := by
  intro I E₁ ev arity rIdx fPos hfPosVal
  let stepSig : P.ζ ⟶ P.ζ.snoc (.inductive (blockSig P b syn bev)) := .step .refl
  let g := ev.recFields[rIdx]
  have hnp1 : (blockSig P b syn bev).nparams = bev.fe.np := rfl
  have hnf1 : ((blockSig P b syn bev).ctors s c).nfields = ev.ordFields.length := rfl
  have hnr1 : ((blockSig P b syn bev).ctors s c).nrecFields = ev.recFields.length := rfl
  rw [Ctx.get_eq_entry_rename _ _ (bev.fe.np + fPos.val) (Nat.add_lt_add_left fPos.isLt bev.fe.np) rfl,
    Ctx.entry_append_right _ _ (Nat.zero_le _) (Nat.le_add_right bev.fe.np fPos.val) (Nat.add_lt_add_left fPos.isLt bev.fe.np)]
  have hcastEnt : ∀ {n₁ n₂ : Nat} (hn : n₁ = n₂)
      (G : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length bev.fe.np n₁)
      (h1 : bev.fe.np ≤ bev.fe.np + fPos.val) (h2 : bev.fe.np + fPos.val < n₂),
      Ctx.entry (G.castEnd hn) h1 h2 = Ctx.entry G h1 (hn ▸ h2) := by intro _ _ hn _ _ _; subst hn; rfl
  simp only [posFields, Env.allFieldTele, Ctor.fieldTele]
  rw [hcastEnt, Ctx.entry_append_right _ _ (Nat.le_add_right _ _)
    (by change bev.fe.np + ev.ordFields.length ≤ bev.fe.np + fPos.val; omega)
    (by change bev.fe.np + fPos.val < bev.fe.np + ev.ordFields.length + ev.recFields.length; have := rIdx.isLt; omega)]
  have hidxEq : bev.fe.np + fPos.val = bev.fe.np + ev.ordFields.length + rIdx.val := by omega
  have hgo : ∀ {p1 p2 : Nat} (hp : p1 = p2)
      (G : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length (bev.fe.np + ev.ordFields.length) (bev.fe.np + ev.ordFields.length + ev.recFields.length))
      (h1 : bev.fe.np + ev.ordFields.length ≤ p1) (h2 : p1 < bev.fe.np + ev.ordFields.length + ev.recFields.length),
      Ctx.entry G h1 h2 = (Ctx.entry G (hp ▸ h1) (hp ▸ h2)).rename (Fin.cast hp.symm) := by
    intro p1 p2 hp _ _ _; subst hp; exact (Expr.rename_id _).symm
  rw [hgo hidxEq]
  have hRecEnt : Ctx.entry (p := bev.fe.np + ev.ordFields.length + rIdx.val)
      (((E₁.get .here).block.ctors s c).recursiveFieldTeleAux (E₁.get .here).block .here Level.param
        (fun i => (Expr.var i).wkN ((blockSig P b syn bev).ctors s c).nfields)
        (Expr.boundVars (blockSig P b syn bev).nparams ((blockSig P b syn bev).ctors s c).nfields 0)
        ((blockSig P b syn bev).ctors s c).nrecFields le_rfl)
      (Nat.le_add_right _ _) (Nat.add_lt_add_left rIdx.isLt _) =
      ((((E₁.get .here).block.ctors s c).recursive rIdx).instantiatedType (E₁.get .here).block .here Level.param
        (fun i => (Expr.var i).wkN ((blockSig P b syn bev).ctors s c).nfields) Subst.id).rename (Fin.castAdd rIdx.val) := by
    have hSubId : Fin.append (fun i : Fin (blockSig P b syn bev).nparams =>
          (Expr.var i : Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length (blockSig P b syn bev).nparams).wkN ((blockSig P b syn bev).ctors s c).nfields)
        (Expr.boundVars (blockSig P b syn bev).nparams ((blockSig P b syn bev).ctors s c).nfields 0) = Subst.id := by
      funext v; cases v using Fin.addCases with
      | left q => simp [Fin.append_left, Expr.wkN_eq_rename, Subst.id]; rfl
      | right f => simp [Fin.append_right, Expr.boundVars, Subst.id]
    simp only [Ctor.recursiveFieldTeleAux, Ctx.entry_ofTypes]
    rw [hSubId, Expr.wkN_eq_rename]; rfl
  rw [hRecEnt, Expr.rename_rename, Expr.rename_rename]
  have hInstEq : (((E₁.get .here).block.ctors s c).recursive rIdx).instantiatedType (E₁.get .here).block .here Level.param
        (fun i => (Expr.var i).wkN ((blockSig P b syn bev).ctors s c).nfields) Subst.id =
      ((((collapseTele P ev g.val g.isLt.le (ev.recTele rIdx)).map stepSig).pi
        ((E₁.get .here).block.sortType .here (toSortIdx b.types.length syn.registry.length (ev.recTargetFin rIdx))
          Level.param (fun q => .var ⟨q.val, by dsimp [blockSig]; omega⟩)
          (fun i => ((axMap Sigs.Prefix.refl (collapseTerm P bev.fe)
            (ev.recIndices rIdx (i.cast (blockSig_allNindices_toSortIdx P b syn bev _)))).subst
            ((collapseSubst P ev g.val g.isLt.le).liftN (ev.recArity rIdx))).map stepSig))).rename
        (Fin.castLE (Nat.add_le_add_left (ev.ordBefore_le_ordFields g.val) bev.fe.np))) :=
    prim_posGetRec_inst P b syn bev s c rIdx
  rw [hInstEq, Expr.rename_rename]; rfl

private theorem blockSig_allCtorArity_inl (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length) :
    (blockSig P b syn bev).allCtorArity (.inl s) c =
      (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).nf :=
  (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).ordFields_add_recFields

private def primPrefixVar {P : Pred} {b : BlockDecl} {syn : BlockSyn b} {bev : BlockEv P b syn}
    {s : Fin b.types.length} {c : Fin (b.types[s]).ctors.length}
    {m : Nat} (hm : m ≤ (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).nf)
    (v : Var (bev.fe.np + m)) :
    Var ((blockSig P b syn bev).nparams + (blockSig P b syn bev).allCtorArity (.inl s) c) :=
  ⟨v.val, Nat.lt_of_lt_of_le v.isLt (Nat.add_le_add_left (hm.trans (blockSig_allCtorArity_inl P b syn bev s c).symm.le) bev.fe.np)⟩

private abbrev primToPubI (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length) :
    Subst (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length
      ((blockSig P b syn bev).nparams + (blockSig P b syn bev).allCtorArity (.inl s) c)
      ((blockSig P b syn bev).nparams + (blockSig P b syn bev).allCtorArity (.inl s) c) :=
  let p := (blockDecor P b syn bev).ctorPerm (.inl s) c
  fun v =>
    if h : v.val < (blockSig P b syn bev).nparams then .var v
    else .var ⟨(blockSig P b syn bev).nparams + (p.toLean ⟨v.val - (blockSig P b syn bev).nparams, by omega⟩).val,
      by have := (p.toLean ⟨v.val - (blockSig P b syn bev).nparams, by omega⟩).isLt; omega⟩

private abbrev primToPosI (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length) :
    Subst (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length
      ((blockSig P b syn bev).nparams + (blockSig P b syn bev).allCtorArity (.inl s) c)
      ((blockSig P b syn bev).nparams + (blockSig P b syn bev).allCtorArity (.inl s) c) :=
  let p := (blockDecor P b syn bev).ctorPerm (.inl s) c
  fun v =>
    if h : v.val < (blockSig P b syn bev).nparams then .var v
    else .var ⟨(blockSig P b syn bev).nparams + (p.toMeta ⟨v.val - (blockSig P b syn bev).nparams, by omega⟩).val,
      by have := (p.toMeta ⟨v.val - (blockSig P b syn bev).nparams, by omega⟩).isLt; omega⟩

private theorem prim_toPubPrefix_castLE (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length) :
    let ev := bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))
    ∀ (m : Nat) (hm : m ≤ ev.nf) (v : Var (bev.fe.np + (ev.ordBefore m).length)),
      (toPubPrefix ev m hm).comp (fun w : Var (bev.fe.np + m) => .var (w.castLE (Nat.add_le_add_left hm bev.fe.np))) v =
        Subst.precomp (fun w => (primToPubI P b syn bev s c w).rename (Fin.cast (congrArg (bev.fe.np + ·) ev.ordFields_add_recFields)))
          (fun u : Var (bev.fe.np + (ev.ordBefore m).length) =>
            (⟨u.val, Nat.lt_of_lt_of_le u.isLt (Nat.add_le_add_left (Nat.le_trans (ev.ordBefore_le_ordFields m) (Nat.le_add_right _ _)) bev.fe.np)⟩ :
              Var ((blockSig P b syn bev).nparams + (blockSig P b syn bev).allCtorArity (.inl s) c))) v := by
  intro ev m hm v
  let p := (blockDecor P b syn bev).ctorPerm (.inl s) c
  by_cases hvp : v.val < bev.fe.np
  · simp [Subst.comp, Subst.precomp, toPubPrefix, primToPubI, hvp]
  · have hnp : ¬ (v.val < (blockSig P b syn bev).nparams) := hvp
    dsimp only [Subst.comp, Subst.precomp, toPubPrefix, primToPubI]
    rw [dite_eq_right hvp, dite_eq_right hnp]
    have hf1 : v.val - bev.fe.np < (ev.ordBefore m).length := by omega
    have hEq1 := congrArg Fin.val (ordBefore_getElem_eq_ordFields ev m (v.val - bev.fe.np) hf1).1
    have hlt2 : v.val - bev.fe.np < ev.ordFields.length :=
      Nat.lt_of_lt_of_le hf1 (ev.ordBefore_le_ordFields _)
    have hpEq : (p.toLean ⟨v.val - bev.fe.np, Nat.lt_of_lt_of_le hlt2 (Nat.le_add_right _ _)⟩).val = (ev.ordFields[v.val - bev.fe.np]'hlt2).val := by
      change (ev.stablePerm.toLean ⟨v.val - bev.fe.np, Nat.lt_of_lt_of_le hlt2 (Nat.le_add_right _ _)⟩).val = _
      simp only [CtorEv.stablePerm, Fin.val_cast, hlt2, ↓reduceDIte]
    exact congrArg Expr.var (Fin.ext (by change bev.fe.np + ((ev.ordBefore m)[v.val - bev.fe.np]'hf1).val = bev.fe.np + (p.toLean _).val; rw [hpEq, hEq1]))

private theorem prim_stageEntry_ord (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length) :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let stepSig : P.ζ ⟶ P.ζ.snoc (.inductive (blockSig P b syn bev)) := .step .refl
    let dec := blockDecor P b syn bev
    let ev := bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))
    let p := dec.ctorPerm (.inl s) c
    let arity := (blockSig P b syn bev).allCtorArity (.inl s) c
    let stageCtx : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length 0 (bev.fe.np + ev.nf) :=
      I.params.map stepSig ++ extMapCtx P b syn bev ev.Φ
    ∀ (f : Fin arity), f.val < ev.ordFields.length →
      E₁[stageCtx] ⊢ stageCtx.get ⟨bev.fe.np + (p.toLean f).val, Nat.add_lt_add_left ((p.toLean f).cast (blockSig_allCtorArity_inl P b syn bev s c)).isLt bev.fe.np⟩ ≡
        (((E₁.get .here).block.params ++ posFields E₁ .here (.inl s) c).get ⟨bev.fe.np + f.val, Nat.add_lt_add_left f.isLt bev.fe.np⟩).subst
          (fun w => (primToPubI P b syn bev s c w).rename (Fin.cast (congrArg (bev.fe.np + ·) ev.ordFields_add_recFields))) typ := by
  intro I E₁ stepSig dec ev p arity stageCtx f hfOrd
  have hArityNf : arity = ev.nf := ev.ordFields_add_recFields
  have hStagePrefWF := primStagePref_wf P b syn bev hlay s c
  have hOrdPhase := prim_ordPhase P b syn bev hlay s c
  have hPosGetOrd := prim_posGetOrd P b syn bev s c
  let stagePref := primStagePref P b syn bev s c
  let toPubI := primToPubI P b syn bev s c
  let g : Fin ev.nf := (p.toLean f).cast hArityNf
  have hwkSub : E₁[stageCtx] ⊢ (fun v : Var (bev.fe.np + g.val) => .var (v.castLE (show bev.fe.np + g.val ≤ bev.fe.np + ev.nf by omega))) ⊣ stagePref g.val g.isLt.le := by
    intro v
    have hget : stageCtx.get (v.castLE (show bev.fe.np + g.val ≤ bev.fe.np + ev.nf by omega)) =
        ((stagePref g.val g.isLt.le).get v).rename (Fin.castLE (show bev.fe.np + g.val ≤ bev.fe.np + ev.nf by omega)) := by
      exact ctx_get_teleTake_castLE (I.params.map stepSig) (extMapCtx P b syn bev ev.Φ) g.val g.isLt.le v
    rw [← Expr.subst_vars] at hget; rw [← hget]
    exact (by
      have := hStagePrefWF ev.nf le_rfl
      dsimp only [stagePref, primStagePref] at this
      rwa [teleTake_full] at this : E₁[stageCtx] ⊢ ok).var (v.castLE (show bev.fe.np + g.val ≤ bev.fe.np + ev.nf by omega))
  have hgEq : g = ev.ordFields[f.val]'hfOrd := by
    apply Fin.ext
    change (ev.stablePerm.toLean f).val = (ev.ordFields[f.val]'hfOrd).val
    simp only [CtorEv.stablePerm, Fin.val_cast, hfOrd, ↓reduceDIte]
  have hordG : ev.isRec g = false := hgEq ▸ ev.ordFields_get_isRec ⟨f.val, hfOrd⟩
  have h1 := ((hOrdPhase ev.nf le_rfl).2 g g.isLt hordG).substitution hwkSub
  have hL : (extMap P b syn bev (teleAt ev.Φ g)).subst (fun v : Var (bev.fe.np + g.val) => .var (v.castLE (show bev.fe.np + g.val ≤ bev.fe.np + ev.nf by omega))) =
      stageCtx.get ⟨bev.fe.np + (p.toLean f).val, Nat.add_lt_add_left ((p.toLean f).cast (blockSig_allCtorArity_inl P b syn bev s c)).isLt bev.fe.np⟩ := by
    rw [Expr.subst_vars, Ctx.get_eq_entry_rename _ _ (bev.fe.np + g.val) (Nat.add_lt_add_left g.isLt _) rfl,
      Ctx.entry_append_right _ _ (Nat.zero_le _) (Nat.le_add_right bev.fe.np g.val) (Nat.add_lt_add_left g.isLt _)]
    congr 1; rw [extMap, extMapCtx, ← axMapCtx_teleAt, teleTake_entry]
  have hR : (((collapseExpr P ev g.val g.isLt.le (ev.ordValAux g hordG)).map stepSig).subst
        (toPubPrefix ev g.val g.isLt.le)).subst (fun v : Var (bev.fe.np + g.val) => .var (v.castLE (show bev.fe.np + g.val ≤ bev.fe.np + ev.nf by omega))) =
      (((E₁.get .here).block.params ++ posFields E₁ .here (.inl s) c).get ⟨bev.fe.np + f.val, Nat.add_lt_add_left f.isLt bev.fe.np⟩).subst
        (fun w => (toPubI w).rename (Fin.cast (congrArg (bev.fe.np + ·) hArityNf))) := by
    rw [Expr.subst_subst]
    have hfOrdBefore : (ev.ordBefore g.val).length = f.val := by
      rw [hgEq]; exact ev.ordBefore_ordFields_get ⟨f.val, hfOrd⟩
    rw [hPosGetOrd g hordG f hfOrdBefore.symm, Expr.rename_subst]
    congr 1; funext v; exact prim_toPubPrefix_castLE P b syn bev s c g.val g.isLt.le v
  rwa [hL, hR] at h1

private theorem prim_stageEntry_rec (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length) :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let stepSig : P.ζ ⟶ P.ζ.snoc (.inductive (blockSig P b syn bev)) := .step .refl
    let dec := blockDecor P b syn bev
    let ev := bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))
    let p := dec.ctorPerm (.inl s) c
    let arity := (blockSig P b syn bev).allCtorArity (.inl s) c
    let stageCtx : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length 0 (bev.fe.np + ev.nf) :=
      I.params.map stepSig ++ extMapCtx P b syn bev ev.Φ
    ∀ (f : Fin arity), ¬ f.val < ev.ordFields.length →
      E₁[stageCtx] ⊢ stageCtx.get ⟨bev.fe.np + (p.toLean f).val, Nat.add_lt_add_left ((p.toLean f).cast (blockSig_allCtorArity_inl P b syn bev s c)).isLt bev.fe.np⟩ ≡
        (((E₁.get .here).block.params ++ posFields E₁ .here (.inl s) c).get ⟨bev.fe.np + f.val, Nat.add_lt_add_left f.isLt bev.fe.np⟩).subst
          (fun w => (primToPubI P b syn bev s c w).rename (Fin.cast (congrArg (bev.fe.np + ·) ev.ordFields_add_recFields))) typ := by
  intro I E₁ stepSig dec ev p arity stageCtx f hfOrd
  have hArityNf : arity = ev.nf := ev.ordFields_add_recFields
  have hStagePrefWF := primStagePref_wf P b syn bev hlay s c
  have hRecPhase := prim_recPhase P b syn bev hlay s c
  have hPosGetRec := prim_posGetRec P b syn bev s c
  let stagePref := primStagePref P b syn bev s c
  let toPubI := primToPubI P b syn bev s c
  let rIdx : Fin ev.recFields.length := ⟨f.val - ev.ordFields.length, by have := f.isLt; change f.val < ev.ordFields.length + ev.recFields.length at this; omega⟩
  let gR : Fin ev.nf := ev.recFields[rIdx]
  have hgEq : (p.toLean f).val = gR.val := by
    change (ev.stablePerm.toLean f).val = (ev.recFields[rIdx]).val
    simp only [CtorEv.stablePerm, Fin.val_cast, hfOrd, ↓reduceDIte]; rfl
  have hwkSubR : E₁[stageCtx] ⊢ (fun v : Var (bev.fe.np + gR.val) =>
      .var (v.castLE (show bev.fe.np + gR.val ≤ bev.fe.np + ev.nf by omega))) ⊣
      stagePref gR.val gR.isLt.le := by
    intro v
    have hget : stageCtx.get (v.castLE (show bev.fe.np + gR.val ≤ bev.fe.np + ev.nf by omega)) =
        ((stagePref gR.val gR.isLt.le).get v).rename (Fin.castLE (show bev.fe.np + gR.val ≤ bev.fe.np + ev.nf by omega)) := by
      exact ctx_get_teleTake_castLE (I.params.map stepSig) (extMapCtx P b syn bev ev.Φ) gR.val gR.isLt.le v
    rw [← Expr.subst_vars] at hget; rw [← hget]
    exact (by
      have := hStagePrefWF ev.nf le_rfl
      dsimp only [stagePref, primStagePref] at this
      rwa [teleTake_full] at this : E₁[stageCtx] ⊢ ok).var (v.castLE (show bev.fe.np + gR.val ≤ bev.fe.np + ev.nf by omega))
  have h1 := (hRecPhase rIdx).substitution hwkSubR
  have hL : (extMap P b syn bev (teleAt ev.Φ gR)).subst
        (fun v : Var (bev.fe.np + gR.val) => .var (v.castLE (show bev.fe.np + gR.val ≤ bev.fe.np + ev.nf by omega))) =
      stageCtx.get ⟨bev.fe.np + (p.toLean f).val, Nat.add_lt_add_left ((p.toLean f).cast (blockSig_allCtorArity_inl P b syn bev s c)).isLt bev.fe.np⟩ := by
    have hidx : (⟨bev.fe.np + (p.toLean f).val, Nat.add_lt_add_left ((p.toLean f).cast (blockSig_allCtorArity_inl P b syn bev s c)).isLt bev.fe.np⟩ : Var (bev.fe.np + ev.nf)) =
        ⟨bev.fe.np + gR.val, Nat.add_lt_add_left gR.isLt bev.fe.np⟩ := Fin.ext (by simp [hgEq])
    rw [hidx, Expr.subst_vars, Ctx.get_eq_entry_rename _ _ (bev.fe.np + gR.val) (Nat.add_lt_add_left gR.isLt _) rfl,
      Ctx.entry_append_right _ _ (Nat.zero_le _) (Nat.le_add_right bev.fe.np gR.val) (Nat.add_lt_add_left gR.isLt _)]
    congr 1; rw [extMap, extMapCtx, ← axMapCtx_teleAt, teleTake_entry]
  have hR : ((primRecPosExpr P b syn bev s c rIdx).subst
        (toPubPrefix ev gR.val gR.isLt.le)).subst
        (fun v : Var (bev.fe.np + gR.val) => .var (v.castLE (show bev.fe.np + gR.val ≤ bev.fe.np + ev.nf by omega))) =
      (((E₁.get .here).block.params ++ posFields E₁ .here (.inl s) c).get ⟨bev.fe.np + f.val, Nat.add_lt_add_left f.isLt bev.fe.np⟩).subst
        (fun w => (toPubI w).rename (Fin.cast (congrArg (bev.fe.np + ·) hArityNf))) := by
    rw [Expr.subst_subst]
    rw [hPosGetRec rIdx f (by change f.val = ev.ordFields.length + (f.val - ev.ordFields.length); omega), Expr.rename_subst]
    congr 1; funext v; exact prim_toPubPrefix_castLE P b syn bev s c gR.val gR.isLt.le v
  rwa [hL, hR] at h1

private theorem prim_stageEntry (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length) :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let stepSig : P.ζ ⟶ P.ζ.snoc (.inductive (blockSig P b syn bev)) := .step .refl
    let dec := blockDecor P b syn bev
    let ev := bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))
    let p := dec.ctorPerm (.inl s) c
    let arity := (blockSig P b syn bev).allCtorArity (.inl s) c
    let stageCtx : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length 0 (bev.fe.np + ev.nf) :=
      I.params.map stepSig ++ extMapCtx P b syn bev ev.Φ
    ∀ (f : Fin arity),
      E₁[stageCtx] ⊢ stageCtx.get ⟨bev.fe.np + (p.toLean f).val, Nat.add_lt_add_left ((p.toLean f).cast (blockSig_allCtorArity_inl P b syn bev s c)).isLt bev.fe.np⟩ ≡
        (((E₁.get .here).block.params ++ posFields E₁ .here (.inl s) c).get ⟨bev.fe.np + f.val, Nat.add_lt_add_left f.isLt bev.fe.np⟩).subst
          (fun w => (primToPubI P b syn bev s c w).rename (Fin.cast (congrArg (bev.fe.np + ·) ev.ordFields_add_recFields))) typ := by
  intro I E₁ stepSig dec ev p arity stageCtx f
  by_cases hfOrd : f.val < ev.ordFields.length
  · exact prim_stageEntry_ord P b syn bev hlay s c f hfOrd
  · exact prim_stageEntry_rec P b syn bev hlay s c f hfOrd

private theorem prim_toPubPrefix_toPosI (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length) :
    let ev := bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))
    ∀ (m : Nat) (hm : m ≤ ev.nf) (v : Var (bev.fe.np + (ev.ordBefore m).length)),
      (toPubPrefix ev m hm).comp (fun w => primToPosI P b syn bev s c (primPrefixVar hm w)) v =
        .var (⟨v.val, Nat.lt_of_lt_of_le v.isLt (Nat.add_le_add_left (Nat.le_trans (ev.ordBefore_le_ordFields m) (Nat.le_add_right _ _)) bev.fe.np)⟩ :
          Var ((blockSig P b syn bev).nparams + (blockSig P b syn bev).allCtorArity (.inl s) c)) := by
  intro ev m hm v
  let p := (blockDecor P b syn bev).ctorPerm (.inl s) c
  have hArityNf : (blockSig P b syn bev).allCtorArity (.inl s) c = ev.nf := ev.ordFields_add_recFields
  by_cases hvp : v.val < bev.fe.np
  · simp [Subst.comp, toPubPrefix, primToPosI, primPrefixVar, hvp]
  · have hf1 : v.val - bev.fe.np < (ev.ordBefore m).length := by omega
    have hEq1 := (ordBefore_getElem_eq_ordFields ev m (v.val - bev.fe.np) hf1).1
    have hltOrd : v.val - bev.fe.np < ev.ordFields.length :=
      Nat.lt_of_lt_of_le hf1 (ev.ordBefore_le_ordFields m)
    have hx : ∀ x : Fin ((blockSig P b syn bev).allCtorArity (.inl s) c),
        x.val = ((ev.ordBefore m)[v.val - bev.fe.np]'hf1).val → (p.toMeta x).val = v.val - bev.fe.np := by
      intro x hxv
      have hOrdE := ev.ordFields_get_isRec ⟨v.val - bev.fe.np, hltOrd⟩
      have hPosE := ev.ordBefore_ordFields_get ⟨v.val - bev.fe.np, hltOrd⟩
      have hFinEq : x.cast hArityNf = ev.ordFields[v.val - bev.fe.np]'hltOrd :=
        Fin.ext (hxv.trans (congrArg Fin.val hEq1.symm))
      change (ev.stablePerm.toMeta x).val = _
      simp only [CtorEv.stablePerm, hFinEq]
      have hOrdE' : ev.isRec (ev.ordFields[v.val - bev.fe.np]'hltOrd) = false := hOrdE
      rw [dite_eq_left hOrdE']
      exact hPosE
    have hkLt := ((ev.ordBefore m)[v.val - bev.fe.np]'hf1).isLt
    have hk0 : ¬ (bev.fe.np + ((ev.ordBefore m)[v.val - bev.fe.np]'hf1).val < bev.fe.np) := by omega
    have hk : ¬ (bev.fe.np + ((ev.ordBefore m)[v.val - bev.fe.np]'hf1).val < (blockSig P b syn bev).nparams) := hk0
    have hfin := hx ⟨bev.fe.np + ((ev.ordBefore m)[v.val - bev.fe.np]'hf1).val - bev.fe.np, by omega⟩ (by dsimp only; omega)
    dsimp only [Subst.comp, toPubPrefix]
    rw [dite_eq_right hvp]
    dsimp only [Expr.subst, primToPosI, primPrefixVar]
    rw [dite_eq_right hk]
    exact congrArg Expr.var (Fin.ext (by
      change bev.fe.np + (p.toMeta ⟨bev.fe.np + ((ev.ordBefore m)[v.val - bev.fe.np]'hf1).val - bev.fe.np, by omega⟩).val = v.val
      omega))

private theorem prim_toPosStage_ord (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length) :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let ev := bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))
    let p := (blockDecor P b syn bev).ctorPerm (.inl s) c
    ∀ (g : Fin ev.nf), ev.isRec g = false →
      (E₁[(E₁.get .here).block.params ++ posFields E₁ .here (.inl s) c] ⊢
        (fun w : Var (bev.fe.np + g.val) => primToPosI P b syn bev s c (primPrefixVar g.isLt.le w)) ⊣
        primStagePref P b syn bev s c g.val g.isLt.le) →
      let fPos := p.toMeta (g.cast ev.ordFields_add_recFields.symm)
      E₁[(E₁.get .here).block.params ++ posFields E₁ .here (.inl s) c] ⊢
        (extMap P b syn bev (teleAt ev.Φ g)).subst (fun w : Var (bev.fe.np + g.val) => primToPosI P b syn bev s c (primPrefixVar g.isLt.le w)) ≡
        ((E₁.get .here).block.params ++ posFields E₁ .here (.inl s) c).get
          ⟨bev.fe.np + fPos.val, Nat.add_lt_add_left fPos.isLt bev.fe.np⟩ typ := by
  intro I E₁ ev p g hordG hSubPrev fPos
  let stepSig : P.ζ ⟶ P.ζ.snoc (.inductive (blockSig P b syn bev)) := .step .refl
  have hArityNf : (blockSig P b syn bev).allCtorArity (.inl s) c = ev.nf := ev.ordFields_add_recFields
  have h1 := ((prim_ordPhase P b syn bev hlay s c ev.nf le_rfl).2 g g.isLt hordG).substitution hSubPrev
  have hR : (((collapseExpr P ev g.val g.isLt.le (ev.ordValAux g hordG)).map stepSig).subst
        (toPubPrefix ev g.val g.isLt.le)).subst (fun w : Var (bev.fe.np + g.val) => primToPosI P b syn bev s c (primPrefixVar g.isLt.le w)) =
      ((E₁.get .here).block.params ++ posFields E₁ .here (.inl s) c).get
        ⟨bev.fe.np + fPos.val, Nat.add_lt_add_left fPos.isLt bev.fe.np⟩ := by
    rw [Expr.subst_subst]
    have hfPosVal : fPos.val = (ev.ordBefore g.val).length := by
      change (ev.stablePerm.toMeta (g.cast hArityNf.symm)).val = _
      have hgC : (g.cast hArityNf.symm).cast hArityNf = g := rfl
      simp [CtorEv.stablePerm, hgC, hordG]
    rw [prim_posGetOrd P b syn bev s c g hordG fPos hfPosVal, ← Expr.subst_vars]
    congr 1; funext v; exact prim_toPubPrefix_toPosI P b syn bev s c g.val g.isLt.le v
  rwa [hR] at h1

private theorem prim_toPosStage_rec (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length) :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let ev := bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))
    let p := (blockDecor P b syn bev).ctorPerm (.inl s) c
    ∀ (rIdx : Fin ev.recFields.length),
      let g := ev.recFields[rIdx]
      (E₁[(E₁.get .here).block.params ++ posFields E₁ .here (.inl s) c] ⊢
        (fun w : Var (bev.fe.np + g.val) => primToPosI P b syn bev s c (primPrefixVar g.isLt.le w)) ⊣
        primStagePref P b syn bev s c g.val g.isLt.le) →
      let fPos := p.toMeta (g.cast ev.ordFields_add_recFields.symm)
      E₁[(E₁.get .here).block.params ++ posFields E₁ .here (.inl s) c] ⊢
        (extMap P b syn bev (teleAt ev.Φ g)).subst (fun w : Var (bev.fe.np + g.val) => primToPosI P b syn bev s c (primPrefixVar g.isLt.le w)) ≡
        ((E₁.get .here).block.params ++ posFields E₁ .here (.inl s) c).get
          ⟨bev.fe.np + fPos.val, Nat.add_lt_add_left fPos.isLt bev.fe.np⟩ typ := by
  intro I E₁ ev p rIdx g hSubPrev fPos
  have hArityNf : (blockSig P b syn bev).allCtorArity (.inl s) c = ev.nf := ev.ordFields_add_recFields
  have hrecG : ev.isRec g = true := ev.recFields_get_isRec rIdx
  have hordG : ev.isRec g ≠ false := by rw [hrecG]; decide
  have h1 := (prim_recPhase P b syn bev hlay s c rIdx).substitution hSubPrev
  have hR : ((primRecPosExpr P b syn bev s c rIdx).subst
        (toPubPrefix ev g.val g.isLt.le)).subst
        (fun w : Var (bev.fe.np + g.val) => primToPosI P b syn bev s c (primPrefixVar g.isLt.le w)) =
      ((E₁.get .here).block.params ++ posFields E₁ .here (.inl s) c).get
        ⟨bev.fe.np + fPos.val, Nat.add_lt_add_left fPos.isLt bev.fe.np⟩ := by
    rw [Expr.subst_subst]
    have hfPosVal : fPos.val = ev.ordFields.length + rIdx.val := by
      change (ev.stablePerm.toMeta (g.cast hArityNf.symm)).val = _
      have hgC : (g.cast hArityNf.symm).cast hArityNf = g := rfl
      have hrb : (ev.recBefore g.val).length = rIdx.val := ev.recBefore_recFields_get rIdx
      simp [CtorEv.stablePerm, hgC, hordG, hrb]
    rw [prim_posGetRec P b syn bev s c rIdx fPos hfPosVal, ← Expr.subst_vars]
    congr 1; funext v; exact prim_toPubPrefix_toPosI P b syn bev s c g.val g.isLt.le v
  rwa [hR] at h1

private theorem prim_toPosStage_last (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length) :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let ev := bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))
    let p := (blockDecor P b syn bev).ctorPerm (.inl s) c
    ∀ (g : Fin ev.nf),
      (E₁[(E₁.get .here).block.params ++ posFields E₁ .here (.inl s) c] ⊢
        (fun w : Var (bev.fe.np + g.val) => primToPosI P b syn bev s c (primPrefixVar g.isLt.le w)) ⊣
        primStagePref P b syn bev s c g.val g.isLt.le) →
      let fPos := p.toMeta (g.cast ev.ordFields_add_recFields.symm)
      E₁[(E₁.get .here).block.params ++ posFields E₁ .here (.inl s) c] ⊢
        (extMap P b syn bev (teleAt ev.Φ g)).subst (fun w : Var (bev.fe.np + g.val) => primToPosI P b syn bev s c (primPrefixVar g.isLt.le w)) ≡
        ((E₁.get .here).block.params ++ posFields E₁ .here (.inl s) c).get
          ⟨bev.fe.np + fPos.val, Nat.add_lt_add_left fPos.isLt bev.fe.np⟩ typ := by
  intro I E₁ ev p g hSubPrev
  by_cases hordG : ev.isRec g = false
  · exact prim_toPosStage_ord P b syn bev hlay s c g hordG hSubPrev
  · have hrecG : ev.isRec g = true := Bool.eq_true_of_not_eq_false hordG
    have hgEq : ev.recFields[(⟨(ev.recBefore g.val).length, ev.recBefore_lt_recFields g hrecG⟩ : Fin ev.recFields.length)] = g :=
      ev.recFields_get_recBefore g hrecG
    revert hSubPrev
    rw [← hgEq]
    exact prim_toPosStage_rec P b syn bev hlay s c _

private theorem prim_toPosStage (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length) :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let ev := bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))
    ∀ (m : Nat) (hm : m ≤ ev.nf),
      E₁[(E₁.get .here).block.params ++ posFields E₁ .here (.inl s) c] ⊢
        (fun v : Var (bev.fe.np + m) => primToPosI P b syn bev s c (primPrefixVar hm v)) ⊣
        primStagePref P b syn bev s c m hm := by
  intro I E₁ ev
  let stepSig : P.ζ ⟶ P.ζ.snoc (.inductive (blockSig P b syn bev)) := .step .refl
  let dec := blockDecor P b syn bev
  let p := dec.ctorPerm (.inl s) c
  let arity := (blockSig P b syn bev).allCtorArity (.inl s) c
  have hE₁ : EnvWF E₁ := blockOf_envWF P b syn bev hlay
  have hArityNf : arity = ev.nf := ev.ordFields_add_recFields
  have hParamsEq : (E₁.get .here).block.params = I.params.map stepSig := by
    change (I.map stepSig).params = I.params.map stepSig; rfl
  have hPosCtxWF : E₁[(E₁.get .here).block.params ++ posFields E₁ .here (.inl s) c] ⊢ ok := by
    have h1 := (ctorCanonVarsR (hE₁.inductiveWF .here) (s := s) (c := c) (ls := (Level.param : Fin syn.universes.length → Level syn.universes.length))).1
    have hEq : (E₁.get .here).block.params ++ posFields E₁ .here (.inl s) c =
        (E₁.get .here).block.params{(Level.param : Fin syn.universes.length → Level syn.universes.length)} ++
          ((((E₁.get .here).block.ctors s c).fieldTele (E₁.get .here).block .here Level.param .var).castEnd (Nat.add_assoc ..)) := by
      simp [posFields, Ctx.instL_param, Env.allFieldTele]
    rwa [hEq]
  let stagePref := primStagePref P b syn bev s c
  let toPosI := primToPosI P b syn bev s c
  intro m; induction m with
  | zero =>
    intro hm v
    have hvp : v.val < bev.fe.np := by omega
    have hst0 : stagePref 0 hm = I.params.map stepSig := by dsimp only [stagePref, primStagePref]; rw [teleTake_zero]; rfl
    simp only [primToPosI, primPrefixVar, show v.val < (blockSig P b syn bev).nparams from hvp, ↓reduceDIte]
    have hget : ((primStagePref P b syn bev s c 0 hm).get v).subst (fun w : Var (bev.fe.np + 0) => primToPosI P b syn bev s c (primPrefixVar hm w)) =
        ((E₁.get .here).block.params ++ posFields E₁ .here (.inl s) c).get (primPrefixVar hm v) := by
      have hv1 : primPrefixVar hm v = (⟨v.val, hvp⟩ : Var (blockSig P b syn bev).nparams).castLE (Nat.le_add_right _ _) := Fin.ext rfl
      rw [show primStagePref P b syn bev s c 0 hm = I.params.map stepSig from hst0, ← hParamsEq, hv1, ctx_get_append_left]
      rw [← Expr.subst_vars]; congr 1; funext u
      simp [primToPosI, primPrefixVar, show u.val < (blockSig P b syn bev).nparams from u.isLt]; rfl
    change E₁[(E₁.get .here).block.params ++ posFields E₁ .here (.inl s) c] ⊢ Expr.var (primPrefixVar hm v) :
      ((primStagePref P b syn bev s c 0 hm).get v).subst (fun w : Var (bev.fe.np + 0) => primToPosI P b syn bev s c (primPrefixVar hm w))
    rw [hget]; exact hPosCtxWF.var (primPrefixVar hm v)
  | succ m ihm =>
    intro hm
    have hSubPrev := ihm (Nat.le_of_succ_le hm)
    let g : Fin ev.nf := ⟨m, hm⟩
    have hStageSucc : primStagePref P b syn bev s c (m + 1) hm =
        (primStagePref P b syn bev s c m (Nat.le_of_succ_le hm)).snoc (extMap P b syn bev (teleAt ev.Φ g)) := by
      dsimp only [primStagePref]; rw [teleTake_succ _ g]
      change (I.params.map stepSig ++ teleTake (extMapCtx P b syn bev ev.Φ) m _).snoc _ = _
      congr 1; rw [extMap, extMapCtx, ← axMapCtx_teleAt]
    let fPos : Fin arity := p.toMeta (g.cast hArityNf.symm)
    have hLastConv : E₁[(E₁.get .here).block.params ++ posFields E₁ .here (.inl s) c] ⊢
        (extMap P b syn bev (teleAt ev.Φ g)).subst (fun w : Var (bev.fe.np + m) => toPosI (primPrefixVar (Nat.le_of_succ_le hm) w)) ≡
        ((E₁.get .here).block.params ++ posFields E₁ .here (.inl s) c).get
          ⟨bev.fe.np + fPos.val, Nat.add_lt_add_left fPos.isLt bev.fe.np⟩ typ :=
      prim_toPosStage_last P b syn bev hlay s c g hSubPrev
    intro v; rw [hStageSucc]
    cases v using Fin.lastCases with
    | last =>
      have hnotp : ¬ (bev.fe.np + m < bev.fe.np) := by omega
      have hEqL : primToPosI P b syn bev s c (primPrefixVar hm (Fin.last (bev.fe.np + m))) =
          .var ⟨bev.fe.np + fPos.val, Nat.add_lt_add_left fPos.isLt bev.fe.np⟩ := by
        simp only [primToPosI, primPrefixVar, Fin.val_last, show ¬ (bev.fe.np + m < (blockSig P b syn bev).nparams) from hnotp, ↓reduceDIte]
        apply congrArg Expr.var; apply Fin.ext
        have harg : (⟨bev.fe.np + m - (blockSig P b syn bev).nparams, by change bev.fe.np + m - bev.fe.np < arity; omega⟩ : Fin arity) = g.cast hArityNf.symm :=
          Fin.ext (by change bev.fe.np + m - bev.fe.np = m; omega)
        change bev.fe.np + (p.toMeta _).val = bev.fe.np + fPos.val
        rw [harg]
      change E₁[(E₁.get .here).block.params ++ posFields E₁ .here (.inl s) c] ⊢
        primToPosI P b syn bev s c (primPrefixVar hm (Fin.last (bev.fe.np + m))) :
        (((primStagePref P b syn bev s c m (Nat.le_of_succ_le hm)).snoc (extMap P b syn bev (teleAt ev.Φ g))).get (Fin.last (bev.fe.np + m))).subst
          (fun v => primToPosI P b syn bev s c (primPrefixVar hm v))
      rw [hEqL, Ctx.get_last, Expr.wk, Expr.wkFrom, Expr.rename_subst]
      have hsub : (extMap P b syn bev (teleAt ev.Φ g)).subst
            (Subst.precomp (fun v => primToPosI P b syn bev s c (primPrefixVar hm v)) (Ren.wkFrom (bev.fe.np + m))) =
          (extMap P b syn bev (teleAt ev.Φ g)).subst (fun w : Var (bev.fe.np + m) => toPosI (primPrefixVar (Nat.le_of_succ_le hm) w)) := by
        congr 1; funext w; simp [Subst.precomp, Ren.wkFrom, primPrefixVar, toPosI]
      rw [hsub]
      exact hLastConv.symm.conv (hPosCtxWF.var ⟨bev.fe.np + fPos.val, Nat.add_lt_add_left fPos.isLt bev.fe.np⟩)
    | cast v =>
      change E₁[(E₁.get .here).block.params ++ posFields E₁ .here (.inl s) c] ⊢
        primToPosI P b syn bev s c (primPrefixVar hm v.castSucc) :
        (((primStagePref P b syn bev s c m (Nat.le_of_succ_le hm)).snoc (extMap P b syn bev (teleAt ev.Φ g))).get v.castSucc).subst
          (fun v => primToPosI P b syn bev s c (primPrefixVar hm v))
      rw [Ctx.get_castSucc, Expr.wk, Expr.wkFrom, Expr.rename_subst]
      have hsub : ((primStagePref P b syn bev s c m (Nat.le_of_succ_le hm)).get v).subst
            (Subst.precomp (fun w => primToPosI P b syn bev s c (primPrefixVar hm w)) (Ren.wkFrom (bev.fe.np.add m))) =
          ((primStagePref P b syn bev s c m (Nat.le_of_succ_le hm)).get v).subst (fun w : Var (bev.fe.np + m) => primToPosI P b syn bev s c (primPrefixVar (Nat.le_of_succ_le hm) w)) := by
        congr 1; funext w; simp [Subst.precomp, Ren.wkFrom, primPrefixVar]
      rw [hsub]; exact hSubPrev v

private theorem prim_toPubI_subst_toPosI (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length)
    (v : Var ((blockSig P b syn bev).nparams + (blockSig P b syn bev).allCtorArity (.inl s) c)) :
    (primToPubI P b syn bev s c v).subst (primToPosI P b syn bev s c) = .var v := by
  let p := (blockDecor P b syn bev).ctorPerm (.inl s) c
  have hNp : (blockSig P b syn bev).nparams = bev.fe.np := rfl
  dsimp only [primToPubI, primToPosI]
  by_cases hv : v.val < (blockSig P b syn bev).nparams
  · rw [dite_eq_left hv]; exact dite_eq_left hv
  · rw [dite_eq_right hv]; dsimp only [Expr.subst]
    have hge : ¬ ((blockSig P b syn bev).nparams + (p.toLean ⟨v.val - (blockSig P b syn bev).nparams, by omega⟩).val < (blockSig P b syn bev).nparams) := by omega
    rw [dite_eq_right hge]
    apply congrArg Expr.var; apply Fin.ext
    have hfin : (⟨(blockSig P b syn bev).nparams + (p.toLean ⟨v.val - (blockSig P b syn bev).nparams, by omega⟩).val -
        (blockSig P b syn bev).nparams, by have := (p.toLean ⟨v.val - (blockSig P b syn bev).nparams, by omega⟩).isLt; omega⟩ : Fin ((blockSig P b syn bev).allCtorArity (.inl s) c)) =
        p.toLean ⟨v.val - (blockSig P b syn bev).nparams, by omega⟩ :=
      Fin.ext (Nat.add_sub_cancel_left _ _)
    have hinv := congrArg Fin.val (p.right_inv ⟨v.val - (blockSig P b syn bev).nparams, by omega⟩)
    dsimp only; rw [hfin, hinv]; dsimp only; omega

private theorem prim_toPosI_subst_toPubI (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length)
    (v : Var ((blockSig P b syn bev).nparams + (blockSig P b syn bev).allCtorArity (.inl s) c)) :
    (primToPosI P b syn bev s c v).subst (primToPubI P b syn bev s c) = .var v := by
  let p := (blockDecor P b syn bev).ctorPerm (.inl s) c
  have hNp : (blockSig P b syn bev).nparams = bev.fe.np := rfl
  dsimp only [primToPubI, primToPosI]
  by_cases hv : v.val < (blockSig P b syn bev).nparams
  · rw [dite_eq_left hv]; exact dite_eq_left hv
  · rw [dite_eq_right hv]; dsimp only [Expr.subst]
    have hge : ¬ ((blockSig P b syn bev).nparams + (p.toMeta ⟨v.val - (blockSig P b syn bev).nparams, by omega⟩).val < (blockSig P b syn bev).nparams) := by omega
    rw [dite_eq_right hge]
    apply congrArg Expr.var; apply Fin.ext
    have hfin : (⟨(blockSig P b syn bev).nparams + (p.toMeta ⟨v.val - (blockSig P b syn bev).nparams, by omega⟩).val -
        (blockSig P b syn bev).nparams, by have := (p.toMeta ⟨v.val - (blockSig P b syn bev).nparams, by omega⟩).isLt; omega⟩ : Fin ((blockSig P b syn bev).allCtorArity (.inl s) c)) =
        p.toMeta ⟨v.val - (blockSig P b syn bev).nparams, by omega⟩ :=
      Fin.ext (Nat.add_sub_cancel_left _ _)
    have hinv := congrArg Fin.val (p.left_inv ⟨v.val - (blockSig P b syn bev).nparams, by omega⟩)
    dsimp only; rw [hfin, hinv]; dsimp only; omega

private theorem prim_ihFieldPos_strictMono (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length)
    (q₁ q₂ : Fin ((blockSig P b syn bev).allCtorNIhs (.inl s) c)) (hlt : q₁.val < q₂.val) :
    (((blockDecor P b syn bev).ctorPerm (.inl s) c).toLean ((blockSig P b syn bev).allCtorIhFieldPos (.inl s) c
      (publicIhCoreIdx (blockDecor P b syn bev) (.inl s) c q₁))).val <
    (((blockDecor P b syn bev).ctorPerm (.inl s) c).toLean ((blockSig P b syn bev).allCtorIhFieldPos (.inl s) c
      (publicIhCoreIdx (blockDecor P b syn bev) (.inl s) c q₂))).val := by
  let ev := bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))
  let p := (blockDecor P b syn bev).ctorPerm (.inl s) c
  rw [publicIhCoreIdx_blockDecor_prim, publicIhCoreIdx_blockDecor_prim]
  have hkey : ∀ f : Fin ev.recFields.length,
      (p.toLean ((blockSig P b syn bev).allCtorIhFieldPos (.inl s) c f)).val = ev.recFields[f].val := fun f => by
    have hge : ¬ (ev.ordFields.length + f.val < ev.ordFields.length) := by omega
    change (ev.stablePerm.toLean ⟨ev.ordFields.length + f.val, _⟩).val = ev.recFields[f].val
    simp only [CtorEv.stablePerm, Fin.val_cast, hge, ↓reduceDIte, Nat.add_sub_cancel_left]
    rfl
  dsimp only; rw [hkey q₁, hkey q₂]
  exact list_filter_finRange_strictMono ev.nf ev.isRec q₁.isLt q₂.isLt hlt

/-- **Primary `RowFieldExchange` (`blockOf_primary_rowFieldExchange`):** X for primary
constructors `(.inl s, c)`, assembling Phase 3 from `prim_ordPhase` and `prim_recPhase`. -/
theorem blockOf_primary_rowFieldExchange (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn) {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length) :
    RowFieldExchange (P.E.snoc (.inductive (blockOf P b syn bev))) .here
      (blockDecor P b syn bev) (.inl s) c := by
  let I := blockOf P b syn bev
  let E₁ := P.E.snoc (.inductive I)
  let stepSig : P.ζ ⟶ P.ζ.snoc (.inductive (blockSig P b syn bev)) := .step .refl
  let preStep : P.E.as ⟶ E₁.as := Env.Prefix.step .refl
  let dec := blockDecor P b syn bev
  let j := Fin.castAdd syn.registry.length s
  let cExp := c.cast (bev.dims_prim_ctors s)
  let ev := bev.ctor j cExp
  let p := dec.ctorPerm (.inl s) c
  let arity := (blockSig P b syn bev).allCtorArity (.inl s) c
  have hE₁ : EnvWF E₁ := blockOf_envWF P b syn bev hlay
  have hArityNf : arity = ev.nf := ev.ordFields_add_recFields
  have hParamsEq : (E₁.get .here).block.params = I.params.map stepSig := by
    change (I.map stepSig).params = I.params.map stepSig; rfl
  let stageCtx : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length 0 (bev.fe.np + ev.nf) :=
    I.params.map stepSig ++ extMapCtx P b syn bev ev.Φ
  let stagePref := primStagePref P b syn bev s c
  have hStagePrefWF := primStagePref_wf P b syn bev hlay s c
  have hStagePub : CtxEquiv E₁ stageCtx
      (I.params.map stepSig ++ (dec.srcFields (.inl s) c).castEnd (congrArg (bev.fe.np + ·) hArityNf)) := by
    have h1 := prim_ctxEquivNoRec P b syn bev hlay s c
    have hweaken : ∀ {n : Nat} {G₁ G₂ : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length 0 n},
        CtxEquivNoRec P.E I G₁ G₂ → CtxEquiv E₁ G₁ G₂ := by
      intro n G₁ G₂ h
      induction h with
      | nil => exact .nil
      | snoc _ ht ih => exact .snoc ih (ht.mono (K₂ := .all) (fun _ _ _ => trivial))
    exact hweaken h1
  have hPubCtxWF : E₁[(E₁.get .here).block.params ++ dec.srcFields (.inl s) c] ⊢ ok := by
    rw [hParamsEq]
    have hStageFullWF : E₁[stageCtx] ⊢ ok := by
      have h1 := hStagePrefWF ev.nf le_rfl
      dsimp only [stagePref, primStagePref] at h1
      rwa [teleTake_full] at h1
    have h1 := ctxEquiv_wf_right hStagePub hStageFullWF
    have hcast : ∀ {n₁ n₂ : Nat} (hn : n₁ = n₂)
        (G₁ : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length 0 bev.fe.np)
        (G₂ : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length bev.fe.np n₁),
        (E₁[G₁ ++ G₂.castEnd hn] ⊢ ok) → (E₁[G₁ ++ G₂] ⊢ ok) := by
      intro _ _ hn _ _ h; subst hn; exact h
    exact hcast (congrArg (bev.fe.np + ·) hArityNf) _ _ h1
  have hPosCtxWF : E₁[(E₁.get .here).block.params ++ posFields E₁ .here (.inl s) c] ⊢ ok := by
    have h1 := (ctorCanonVarsR (hE₁.inductiveWF .here) (s := s) (c := c) (ls := (Level.param : Fin syn.universes.length → Level syn.universes.length))).1
    have hEq : (E₁.get .here).block.params ++ posFields E₁ .here (.inl s) c =
        (E₁.get .here).block.params{(Level.param : Fin syn.universes.length → Level syn.universes.length)} ++
          ((((E₁.get .here).block.ctors s c).fieldTele (E₁.get .here).block .here Level.param .var).castEnd (Nat.add_assoc ..)) := by
      simp [posFields, Ctx.instL_param, Env.allFieldTele]
    rwa [hEq]
  have hOrdPhase := prim_ordPhase P b syn bev hlay s c
  have hRecPhase := prim_recPhase P b syn bev hlay s c
  -- **Phase 3:** assemble `toPubSubst`, `toPosSubst`, inverse equations, per-field `TypeEq`, target indices, and IHs!
  have hNp : (blockSig P b syn bev).nparams = bev.fe.np := rfl
  have hArityDef : arity = ev.ordFields.length + ev.recFields.length := rfl
  let toPubI := primToPubI P b syn bev s c
  let toPosI := primToPosI P b syn bev s c
  have hInv1 : ∀ v : Var ((blockSig P b syn bev).nparams + arity), (toPubI v).subst toPosI = .var v :=
    prim_toPubI_subst_toPosI P b syn bev s c
  have hInv2 : ∀ v : Var ((blockSig P b syn bev).nparams + arity), (toPosI v).subst toPubI = .var v :=
    prim_toPosI_subst_toPubI P b syn bev s c
  have hStageEntry := prim_stageEntry P b syn bev hlay s c
  -- Transport `hStageEntry` from `stageCtx` to `pubCtx` along `hStagePub`:
  have hPubEntry : ∀ f : Fin arity,
      E₁[(E₁.get .here).block.params ++ dec.srcFields (.inl s) c] ⊢
        ((E₁.get .here).block.params ++ dec.srcFields (.inl s) c).get ⟨(blockSig P b syn bev).nparams + (p.toLean f).val, by have := (p.toLean f).isLt; omega⟩ ≡
        (((E₁.get .here).block.params ++ posFields E₁ .here (.inl s) c).get ⟨(blockSig P b syn bev).nparams + f.val, by have := f.isLt; omega⟩).subst toPubI typ := by
    intro f
    have h1 := typeEq_map_ctx (ctxEquiv_toRight hStagePub) (hStageEntry f)
    have hgetEq := ctxEquiv_get_eq hStagePub ⟨bev.fe.np + (p.toLean f).val, by have := (p.toLean f).isLt; omega⟩
    have h2 := (typeEq_map_ctx (ctxEquiv_toRight hStagePub) hgetEq).symm.trans h1
    rw [hParamsEq]
    have huncast : ∀ {n₁ n₂ : Nat} (hn : n₁ = n₂)
        (G₁ : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length 0 bev.fe.np)
        (G₂ : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length bev.fe.np n₁)
        (A B : Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length n₁),
        (E₁[G₁ ++ G₂.castEnd hn] ⊢ A.rename (Fin.cast hn) ≡ B.rename (Fin.cast hn) typ) →
        E₁[G₁ ++ G₂] ⊢ A ≡ B typ := by
      intro _ _ hn _ _ _ _ h; subst hn
      have hrid : ∀ {n : Nat} (e : Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length n),
          e.rename (Fin.cast rfl) = e := fun e => Expr.rename_id e
      simp only [Tele.castEnd, hrid] at h; exact h
    apply huncast (congrArg (bev.fe.np + ·) hArityNf)
    have hL : ((I.params.map stepSig ++ dec.srcFields (.inl s) c).get ⟨bev.fe.np + (p.toLean f).val, by have := (p.toLean f).isLt; omega⟩).rename
          (Fin.cast (congrArg (bev.fe.np + ·) hArityNf)) =
        (I.params.map stepSig ++ (dec.srcFields (.inl s) c).castEnd (congrArg (bev.fe.np + ·) hArityNf)).get
          ⟨bev.fe.np + (p.toLean f).val, by have := (p.toLean f).isLt; omega⟩ := by
      have hcastGet : ∀ {n₁ n₂ : Nat} (hn : n₁ = n₂)
          (G₁ : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length 0 bev.fe.np)
          (G₂ : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length bev.fe.np n₁) (w : Var n₁),
          ((G₁ ++ G₂).get w).rename (Fin.cast hn) = (G₁ ++ G₂.castEnd hn).get (w.cast hn) := by
        intro _ _ hn _ _ _; subst hn; exact Expr.rename_id _
      exact hcastGet (congrArg (bev.fe.np + ·) hArityNf) _ _ _
    have hR : ((((I.params.map stepSig ++ posFields E₁ .here (.inl s) c).get ⟨bev.fe.np + f.val, Nat.add_lt_add_left f.isLt bev.fe.np⟩).subst toPubI).rename
          (Fin.cast (congrArg (bev.fe.np + ·) hArityNf))) =
        (((E₁.get .here).block.params ++ posFields E₁ .here (.inl s) c).get ⟨bev.fe.np + f.val, Nat.add_lt_add_left f.isLt bev.fe.np⟩).subst
          (fun w => (toPubI w).rename (Fin.cast (congrArg (bev.fe.np + ·) hArityNf))) := by
      rw [← hParamsEq, Expr.subst_rename]; rfl
    rw [hL, hR]; exact h2
  -- Derive `toPubI` `SubstWF` directly from `hPubEntry`!
  have hToPubWF : E₁[(E₁.get .here).block.params ++ dec.srcFields (.inl s) c] ⊢
      toPubI ⊣ (E₁.get .here).block.params ++ posFields E₁ .here (.inl s) c := by
    intro v
    by_cases hv : v.val < (blockSig P b syn bev).nparams
    · simp only [toPubI, primToPubI, hv, ↓reduceDIte]
      have hgetL : ((E₁.get .here).block.params ++ posFields E₁ .here (.inl s) c).get v =
          ((E₁.get .here).block.params.get ⟨v.val, hv⟩).rename (Fin.castLE (Nat.le_add_right _ _)) := by
        have hv1 : v = (⟨v.val, hv⟩ : Var _).castLE (Nat.le_add_right _ _) := Fin.ext rfl
        conv_lhs => rw [hv1]
        exact ctx_get_append_left _ _ _ _
      have hgetR : ((E₁.get .here).block.params ++ dec.srcFields (.inl s) c).get v =
          ((E₁.get .here).block.params.get ⟨v.val, hv⟩).rename (Fin.castLE (Nat.le_add_right _ _)) := by
        have hv1 : v = (⟨v.val, hv⟩ : Var _).castLE (Nat.le_add_right _ _) := Fin.ext rfl
        conv_lhs => rw [hv1]
        exact ctx_get_append_left _ _ _ _
      have hsubId : (((E₁.get .here).block.params.get ⟨v.val, hv⟩).rename (Fin.castLE (Nat.le_add_right _ _))).subst toPubI =
          ((E₁.get .here).block.params.get ⟨v.val, hv⟩).rename (Fin.castLE (Nat.le_add_right _ _)) := by
        rw [Expr.rename_subst, ← Expr.subst_vars]; congr 1; funext u; simp [Subst.precomp, toPubI, primToPubI, u.isLt]
      rw [hgetL, hsubId, ← hgetR]; exact hPubCtxWF.var v
    · let f : Fin arity := ⟨v.val - (blockSig P b syn bev).nparams, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hv) v.isLt⟩
      have hvEq : v = ⟨(blockSig P b syn bev).nparams + f.val, Nat.add_lt_add_left f.isLt _⟩ := Fin.ext (by simp [f]; omega)
      simp only [toPubI, primToPubI, hv, ↓reduceDIte]
      have hres := (hPubEntry f).conv (hPubCtxWF.var ⟨(blockSig P b syn bev).nparams + (p.toLean f).val, Nat.add_lt_add_left (p.toLean f).isLt _⟩)
      have hgoal : ∀ (w : Var ((blockSig P b syn bev).nparams + arity)),
          w = ⟨(blockSig P b syn bev).nparams + f.val, Nat.add_lt_add_left f.isLt _⟩ →
          E₁[(E₁.get .here).block.params ++ dec.srcFields (.inl s) c] ⊢
            .var ⟨(blockSig P b syn bev).nparams + (p.toLean f).val, Nat.add_lt_add_left (p.toLean f).isLt _⟩ :
            (((E₁.get .here).block.params ++ posFields E₁ .here (.inl s) c).get w).subst toPubI := by
        intro w hw; subst hw; exact hres
      exact hgoal v hvEq
  have hToPosWF : E₁[(E₁.get .here).block.params ++ posFields E₁ .here (.inl s) c] ⊢
      toPosI ⊣ (E₁.get .here).block.params ++ dec.srcFields (.inl s) c := by
    have h1 := prim_toPosStage P b syn bev hlay s c ev.nf le_rfl
    dsimp only [primStagePref] at h1
    rw [teleTake_full] at h1
    have h2 := ctxEquiv_substWF_left hStagePub h1
    rw [hParamsEq]
    intro v
    have hv := h2 (v.cast (congrArg (bev.fe.np + ·) hArityNf))
    have hcastGet : ∀ {n₁ n₂ : Nat} (hn : n₁ = n₂)
        (G₁ : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length 0 bev.fe.np)
        (G₂ : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length bev.fe.np n₁) (w : Var n₁),
        (G₁ ++ G₂.castEnd hn).get (w.cast hn) = ((G₁ ++ G₂).get w).rename (Fin.cast hn) := by
      intro _ _ hn _ _ _; subst hn; exact (Expr.rename_id _).symm
    rw [hcastGet, Expr.rename_subst] at hv
    have hsubEq : Subst.precomp (fun w : Var ((blockSig P b syn bev).nparams + ev.nf) => primToPosI P b syn bev s c (primPrefixVar le_rfl w))
          (Fin.cast (congrArg ((blockSig P b syn bev).nparams + ·) hArityNf)) = toPosI := by
      funext w; rfl
    rw [hsubEq] at hv
    exact hv
  have hEntry : ∀ f : Fin arity,
      TypeEqR E₁ .all ((E₁.get .here).block.params ++ dec.srcFields (.inl s) c)
        (((E₁.get .here).block.params ++ dec.srcFields (.inl s) c).get ⟨(blockSig P b syn bev).nparams + (p.toLean f).val, by have := (p.toLean f).isLt; omega⟩)
        ((((E₁.get .here).block.params ++ posFields E₁ .here (.inl s) c).get ⟨(blockSig P b syn bev).nparams + f.val, by have := f.isLt; omega⟩).subst toPubI) ∧
      TypeEqR E₁ .all ((E₁.get .here).block.params ++ posFields E₁ .here (.inl s) c)
        (((E₁.get .here).block.params ++ posFields E₁ .here (.inl s) c).get ⟨(blockSig P b syn bev).nparams + f.val, by have := f.isLt; omega⟩)
        ((((E₁.get .here).block.params ++ dec.srcFields (.inl s) c).get ⟨(blockSig P b syn bev).nparams + (p.toLean f).val, by have := (p.toLean f).isLt; omega⟩).subst toPosI) := by
    intro f
    refine ⟨hPubEntry f, ?_⟩
    have hRev := ((hPubEntry f).substitution hToPosWF).symm
    rw [Expr.subst_subst] at hRev
    have hCompId : Subst.comp toPubI toPosI = Subst.id := funext fun v => hInv1 v
    rw [hCompId, Expr.subst_id] at hRev
    exact hRev
  have hTarget : ∀ k : Fin ((blockSig P b syn bev).allNindices (.inl s)),
      (∃ tyPub, E₁[(E₁.get .here).block.params ++ dec.srcFields (.inl s) c] ⊢
        E₁.allTargetIndex .here Level.param (fun q => .var ⟨q.val, by omega⟩) (.inl s) c
          (fun f => .var ⟨(blockSig P b syn bev).nparams + (p.toLean ⟨f.val, by dsimp [arity, IndSig.allCtorArity]; omega⟩).val,
            by have := (p.toLean ⟨f.val, by dsimp [arity, IndSig.allCtorArity]; omega⟩).isLt; omega⟩) k ≡
        (E₁.allTargetIndex .here Level.param (fun q => .var ⟨q.val, by omega⟩) (.inl s) c
          (fun f => .var ⟨(blockSig P b syn bev).nparams + f.val, by dsimp [arity, IndSig.allCtorArity]; omega⟩) k).subst toPubI : tyPub) ∧
      (∃ tyPos, E₁[(E₁.get .here).block.params ++ posFields E₁ .here (.inl s) c] ⊢
        E₁.allTargetIndex .here Level.param (fun q => .var ⟨q.val, by omega⟩) (.inl s) c
          (fun f => .var ⟨(blockSig P b syn bev).nparams + f.val, by dsimp [arity, IndSig.allCtorArity]; omega⟩) k ≡
        (E₁.allTargetIndex .here Level.param (fun q => .var ⟨q.val, by omega⟩) (.inl s) c
          (fun f => .var ⟨(blockSig P b syn bev).nparams + (p.toLean ⟨f.val, by dsimp [arity, IndSig.allCtorArity]; omega⟩).val,
            by have := (p.toLean ⟨f.val, by dsimp [arity, IndSig.allCtorArity]; omega⟩).isLt; omega⟩) k).subst toPosI : tyPos) := by
    intro k
    have hPosTy : ∃ tyPos, E₁[(E₁.get .here).block.params ++ posFields E₁ .here (.inl s) c] ⊢
        E₁.allTargetIndex .here Level.param (fun q => .var ⟨q.val, by omega⟩) (.inl s) c
          (fun f => .var ⟨(blockSig P b syn bev).nparams + f.val, by dsimp [arity, IndSig.allCtorArity]; omega⟩) k : tyPos := by
      have hCtorWF := (blockOf_wf P b syn bev hlay).ctors s c
      have hSubOrd : E₁[(E₁.get .here).block.params ++ posFields E₁ .here (.inl s) c] ⊢
          Fin.append (fun q : Fin (blockSig P b syn bev).nparams => .var ⟨q.val, Nat.lt_of_lt_of_le q.isLt (Nat.le_add_right _ _)⟩)
            (fun f : Fin ((blockSig P b syn bev).ctors s c).nfields => .var ⟨(blockSig P b syn bev).nparams + f.val, Nat.add_lt_add_left (Nat.lt_of_lt_of_le f.isLt (Nat.le_add_right _ _)) _⟩) ⊣
          (I.params ++ (I.ctors s c).ordinaryTele).map stepSig := by
        intro v
        have hwk : ((E₁.get .here).block.params ++ posFields E₁ .here (.inl s) c).get ⟨v.val, Nat.lt_of_lt_of_le v.isLt (Nat.add_le_add_left (Nat.le_add_right _ _) _)⟩ =
            (((I.params ++ (I.ctors s c).ordinaryTele).map stepSig).get v).rename
              (Fin.castLE (Nat.add_le_add_left (Nat.le_add_right _ _) _)) := by
          have hblk : (E₁.get .here).block = I.map stepSig := Entry.block_map (.inductive I) stepSig
          have hOrdId : ((E₁.get .here).block.ctors s c).ordinaryFieldTele .here Level.param .var =
              (I.ctors s c).ordinaryTele.map stepSig := by
            rw [Ctor.ordinaryFieldTele, Ctor.ordinaryFieldTeleAux, Ctx.instL_param]
            change Ctx.substN Subst.id _ _ = _
            rw [ctx_substN_id _ _, hblk]
            exact (Ctor.ordinaryTeleAux_map stepSig (I.ctors s c) _ le_rfl).symm
          have hPosSplit : (E₁.get .here).block.params ++ posFields E₁ .here (.inl s) c =
              (((I.params ++ (I.ctors s c).ordinaryTele).map stepSig) ++
                (((E₁.get .here).block.ctors s c).recursiveFieldTeleAux (E₁.get .here).block .here Level.param
                  (fun i => (Expr.var i).wkN ((blockSig P b syn bev).ctors s c).nfields)
                  (Expr.boundVars (blockSig P b syn bev).nparams ((blockSig P b syn bev).ctors s c).nfields 0)
                  ((blockSig P b syn bev).ctors s c).nrecFields le_rfl)).castEnd (Nat.add_assoc ..) := by
            simp only [posFields, Env.allFieldTele, Ctor.fieldTele]
            have hcastApp : ∀ {n₁ n₂ : Nat} (hn : n₁ = n₂)
                (G₁ : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length 0 (blockSig P b syn bev).nparams)
                (G₂ : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length (blockSig P b syn bev).nparams n₁),
                G₁ ++ G₂.castEnd hn = (G₁ ++ G₂).castEnd hn := by intro _ _ hn _ _; subst hn; rfl
            rw [hcastApp, ← Tele.append_assoc, hParamsEq, hOrdId, Ctx.map_append]
          have hgetCast : ∀ {n₁ n₂ : Nat} (hn : n₁ = n₂)
              (G : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length 0 n₁) (w : Var n₂),
              Ctx.get w (G.castEnd hn) = (Ctx.get (w.cast hn.symm) G).rename (Fin.cast hn) := by
            intro _ _ hn _ _; subst hn; exact (Expr.rename_id _).symm
          rw [hPosSplit, hgetCast]
          have hvCast : (⟨v.val, Nat.lt_of_lt_of_le v.isLt (Nat.add_le_add_left (Nat.le_add_right _ _) _)⟩ : Var ((blockSig P b syn bev).nparams + (((blockSig P b syn bev).ctors s c).nfields + ((blockSig P b syn bev).ctors s c).nrecFields))).cast (Nat.add_assoc ..).symm =
              v.castLE (Nat.le_add_right _ _) := Fin.ext rfl
          rw [hvCast, ctx_get_append_left, Expr.rename_rename]; rfl
        have hsubEq : (((I.params ++ (I.ctors s c).ordinaryTele).map stepSig).get v).subst
              (Fin.append (fun q : Fin (blockSig P b syn bev).nparams => .var ⟨q.val, Nat.lt_of_lt_of_le q.isLt (Nat.le_add_right _ (((blockSig P b syn bev).ctors s c).nfields + ((blockSig P b syn bev).ctors s c).nrecFields))⟩)
                (fun f : Fin ((blockSig P b syn bev).ctors s c).nfields => .var ⟨(blockSig P b syn bev).nparams + f.val, Nat.add_lt_add_left (Nat.lt_of_lt_of_le f.isLt (Nat.le_add_right _ ((blockSig P b syn bev).ctors s c).nrecFields)) _⟩)) =
            (((I.params ++ (I.ctors s c).ordinaryTele).map stepSig).get v).rename
              (Fin.castLE (Nat.add_le_add_left (Nat.le_add_right _ ((blockSig P b syn bev).ctors s c).nrecFields) _)) := by
          rw [← Expr.subst_vars]; congr 1; funext u; cases u using Fin.addCases with
          | left q => simp [Fin.append_left]; rfl
          | right f => simp [Fin.append_right]; rfl
        have hvEq : Fin.append (fun q : Fin (blockSig P b syn bev).nparams =>
              (Expr.var ⟨q.val, Nat.lt_of_lt_of_le q.isLt (Nat.le_add_right _ (((blockSig P b syn bev).ctors s c).nfields + ((blockSig P b syn bev).ctors s c).nrecFields))⟩ :
                Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length ((blockSig P b syn bev).nparams + (((blockSig P b syn bev).ctors s c).nfields + ((blockSig P b syn bev).ctors s c).nrecFields))))
              (fun f : Fin ((blockSig P b syn bev).ctors s c).nfields =>
                Expr.var ⟨(blockSig P b syn bev).nparams + f.val, Nat.add_lt_add_left (Nat.lt_of_lt_of_le f.isLt (Nat.le_add_right _ ((blockSig P b syn bev).ctors s c).nrecFields)) _⟩) v =
            Expr.var ⟨v.val, Nat.lt_of_lt_of_le v.isLt (Nat.add_le_add_left (Nat.le_add_right _ ((blockSig P b syn bev).ctors s c).nrecFields) _)⟩ := by
          cases v using Fin.addCases with
          | left q => simp [Fin.append_left]
          | right f => simp [Fin.append_right]
        rw [hvEq, hsubEq, ← hwk]
        exact hPosCtxWF.var ⟨v.val, Nat.lt_of_lt_of_le v.isLt (Nat.add_le_add_left (Nat.le_add_right _ _) _)⟩
      have hti := ((hCtorWF.targetIndices k).map preStep).substitution hSubOrd
      have hblk : (E₁.get .here).block = I.map stepSig := Entry.block_map (.inductive I) stepSig
      have htiEq : (((I.ctors s c).targetIndices k).map stepSig).subst
            (Fin.append (fun q : Fin (blockSig P b syn bev).nparams => .var ⟨q.val, Nat.lt_of_lt_of_le q.isLt (Nat.le_add_right _ (((blockSig P b syn bev).ctors s c).nfields + ((blockSig P b syn bev).ctors s c).nrecFields))⟩)
              (fun f : Fin ((blockSig P b syn bev).ctors s c).nfields => .var ⟨(blockSig P b syn bev).nparams + f.val, Nat.add_lt_add_left (Nat.lt_of_lt_of_le f.isLt (Nat.le_add_right _ ((blockSig P b syn bev).ctors s c).nrecFields)) _⟩)) =
          E₁.allTargetIndex .here Level.param (fun q => .var ⟨q.val, Nat.lt_of_lt_of_le q.isLt (Nat.le_add_right _ (((blockSig P b syn bev).ctors s c).nfields + ((blockSig P b syn bev).ctors s c).nrecFields))⟩) (.inl s) c
            (fun f => .var ⟨(blockSig P b syn bev).nparams + f.val, Nat.add_lt_add_left (Nat.lt_of_lt_of_le f.isLt (Nat.le_add_right _ ((blockSig P b syn bev).ctors s c).nrecFields)) _⟩) k := by
        simp only [Env.allTargetIndex, Ctor.targetIndex, hblk, Inductive.map, Ctor.map, Expr.instL_param]
      have hps : preStep.sigs = stepSig := rfl
      rw [hps, htiEq] at hti
      exact ⟨_, hti⟩
    obtain ⟨tyPos, htyPos⟩ := hPosTy
    refine ⟨⟨tyPos.subst toPubI, ?_⟩, ⟨tyPos, ?_⟩⟩
    · have hsub := htyPos.substitution hToPubWF
      rw [allTargetIndex_subst_toPub dec (.inl s) c k] at hsub ⊢; exact hsub
    · rw [allTargetIndex_subst_toPos dec (.inl s) c k]; exact htyPos
  refine ⟨hPubCtxWF, hPosCtxWF, hToPubWF, hToPosWF, hInv1, hInv2, hEntry, hTarget, ?_, ?_⟩
  · intro q
    exact (hEntry ((blockSig P b syn bev).allCtorIhFieldPos (.inl s) c (publicIhCoreIdx dec (.inl s) c q))).1
  · intro q₁ q₂ hlt
    exact prim_ihFieldPos_strictMono P b syn bev s c q₁ q₂ hlt

/-! ### 5. Constructor head-spec type equivalence (`blockOf_pubCtor_typeEq`) -/

private theorem prim_pubCtor_retSub (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn) {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length) :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let stepSig : P.ζ ⟶ P.ζ.snoc (.inductive (blockSig P b syn bev)) := .step .refl
    let j := Fin.castAdd syn.registry.length s
    let cExp := c.cast (bev.dims_prim_ctors s)
    let ev := bev.ctor j cExp
    E₁[I.params.map stepSig ++ extMapCtx P b syn bev ev.Φ] ⊢[.noRec]
      Fin.append (fun q : Fin bev.fe.np => .var ⟨q.val, by omega⟩)
        (fun i => extMap P b syn bev (ev.is i)) ⊣
      Ctx.map stepSig (bev.fe.params ++ bev.fe.indices j) := by
  intro I E₁ stepSig j cExp ev
  have hExpFull_wf : bev.fe.teleEnv[bev.fe.paramsUp (b.types.length + syn.registry.length) ++ ev.Φ] ⊢ ok := by
    have h1 := ev.ctxWF_prefix ev.nf le_rfl; rw [teleTake_full] at h1
    exact bev.fe.exp_to_tele_ctxWF h1
  have ⟨_, hRetBody⟩ := pi_body_sort (bev.fe.exp_to_tele ev.ty_conv.right)
  rw [Tele.nil_append] at hRetBody
  have ⟨hRetSub_exp, _⟩ := famAx_apps_inv P.wf bev.fe hExpFull_wf j
    (paramVars bev.fe.np (Nat.le_add_right _ _)) ev.is hRetBody
  intro w
  have hw0 := extMap_defeq P b syn bev hlay (bev.fe.tele_to_exp (hRetSub_exp w))
  have hEq : extMapCtx P b syn bev (bev.fe.paramsUp (b.types.length + syn.registry.length) ++ ev.Φ) =
      I.params.map stepSig ++ extMapCtx P b syn bev ev.Φ := by
    rw [extMapCtx, axMapCtx_append, ← extMapCtx, ← extMapCtx]; congr 1
    simp only [extMapCtx, FormerEv.paramsUp, I, blockOf]
    exact axMapCtx_of_prefix stepSig (extTerm P b syn bev) bev.fe.params
  rw [hEq] at hw0
  have hsubEq : (fun v => extMap P b syn bev (Fin.append (paramVars bev.fe.np (Nat.le_add_right _ _)) ev.is v)) =
      Fin.append (fun q : Fin bev.fe.np => .var ⟨q.val, by omega⟩)
        (fun i => extMap P b syn bev (ev.is i)) := by
    funext v; cases v using Fin.addCases with
    | left q => simp only [Fin.append_left]; rfl
    | right i => simp [Fin.append_right]
  have htyEq : extMap P b syn bev ((((bev.fe.params ++ bev.fe.indices j).map
        (famAxPrefix P.ζ syn.universes.length (b.types.length + syn.registry.length))).get w).subst
        (Fin.append (paramVars bev.fe.np (Nat.le_add_right _ _)) ev.is)) =
      (((bev.fe.params ++ bev.fe.indices j).map stepSig).get w).subst
        (Fin.append (fun q : Fin bev.fe.np => .var ⟨q.val, by omega⟩)
          (fun i => extMap P b syn bev (ev.is i))) := by
    rw [extMap, ← axMap_subst, Ctx.get_map, axMap_of_prefix, ← Ctx.get_map]
    exact congrArg (Expr.subst · _) hsubEq
  rw [congrFun hsubEq w, htyEq] at hw0; exact hw0

private theorem prim_pubCtor_indCongr (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn) {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length) :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let stepSig : P.ζ ⟶ P.ζ.snoc (.inductive (blockSig P b syn bev)) := .step .refl
    let j := Fin.castAdd syn.registry.length s
    let cExp := c.cast (bev.dims_prim_ctors s)
    let ev := bev.ctor j cExp
    let p := (blockDecor P b syn bev).ctorPerm (.inl s) c
    E₁[I.params.map stepSig ++ extMapCtx P b syn bev ev.Φ] ⊢
      .ind .here s Level.param (fun q => .var ⟨q.val, Nat.lt_of_lt_of_le q.isLt (Nat.le_add_right _ _)⟩) (fun i => extMap P b syn bev (ev.is i)) ≡
      .ind .here s Level.param (fun q => .var ⟨q.val, Nat.lt_of_lt_of_le q.isLt (Nat.le_add_right _ _)⟩)
        (fun i => ((E₁.get .here).block.ctors s c).targetIndex Level.param
          (fun q => .var ⟨q.val, Nat.lt_of_lt_of_le q.isLt (Nat.le_add_right _ _)⟩)
          (fun f => .var ⟨bev.fe.np + (p.toLean ⟨f.val, Nat.lt_of_lt_of_le f.isLt (Nat.le_add_right _ _)⟩).val,
            Nat.add_lt_add_left (Nat.lt_of_lt_of_eq (p.toLean ⟨f.val, Nat.lt_of_lt_of_le f.isLt (Nat.le_add_right _ _)⟩).isLt (blockSig_allCtorArity_inl P b syn bev s c)) bev.fe.np⟩) i) :
      .sort bev.fe.level := by
  intro I E₁ stepSig j cExp ev p
  let arity := (blockSig P b syn bev).allCtorArity (.inl s) c
  have hE₁ : EnvWF E₁ := blockOf_envWF P b syn bev hlay
  have hArityNf : arity = ev.nf := ev.ordFields_add_recFields
  have hParamsEq : (E₁.get .here).block.params = I.params.map stepSig := by
    change (I.map stepSig).params = I.params.map stepSig; rfl
  have hNp : (blockSig P b syn bev).nparams = bev.fe.np := rfl
  have hΓFull_wf : E₁[I.params.map stepSig ++ extMapCtx P b syn bev ev.Φ] ⊢ ok := by
    have h1 := primStagePref_wf P b syn bev hlay s c ev.nf le_rfl
    dsimp only [primStagePref] at h1
    rwa [teleTake_full] at h1
  have hExpFull_wf : bev.fe.teleEnv[bev.fe.paramsUp (b.types.length + syn.registry.length) ++ ev.Φ] ⊢ ok := by
    have h1 := ev.ctxWF_prefix ev.nf le_rfl; rw [teleTake_full] at h1
    exact bev.fe.exp_to_tele_ctxWF h1
  have ⟨_, hRetBody⟩ := pi_body_sort (bev.fe.exp_to_tele ev.ty_conv.right)
  rw [Tele.nil_append] at hRetBody
  have ⟨hRetSub_exp, _⟩ := famAx_apps_inv P.wf bev.fe hExpFull_wf j
    (paramVars bev.fe.np (Nat.le_add_right _ _)) ev.is hRetBody
  have hRetSub_noRec : E₁[I.params.map stepSig ++ extMapCtx P b syn bev ev.Φ] ⊢[.noRec]
      Fin.append (fun q : Fin bev.fe.np => .var ⟨q.val, by omega⟩)
        (fun i => extMap P b syn bev (ev.is i)) ⊣
      Ctx.map stepSig (bev.fe.params ++ bev.fe.indices j) :=
    prim_pubCtor_retSub P b syn bev hlay s c
  have hRetLay := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j cExp
  obtain ⟨hdR, idxR, _, hRetSp, hIdxRLen, hIdxRClean⟩ := hRetLay
  have hOpen := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j cExp
  have hRetCl : (syn.ret j cExp).ClosedAt 0 := hOpen.2.2.2.2.2.2.2
  have hRetAv : (syn.ret j cExp).AvoidsPriv bev.priv := (primary_fields_ret_avoidsPriv P b syn bev hlay s c).2
  have hSubFullOrd : E₁[I.params.map stepSig ++ extMapCtx P b syn bev ev.Φ] ⊢
      toPubPrefix ev ev.nf le_rfl ⊣ (ordCtx P ev ev.nf le_rfl).map stepSig := by
    have h1 := (prim_ordPhase P b syn bev hlay s c ev.nf le_rfl).1
    dsimp only [primStagePref] at h1
    rwa [teleTake_full] at h1
  have hIdxEq : ∀ i : Fin ((blockSig P b syn bev).nindices s),
      E₁[I.params.map stepSig ++ extMapCtx P b syn bev ev.Φ] ⊢
        extMap P b syn bev (ev.is i) ≡
        ((E₁.get .here).block.ctors s c).targetIndex Level.param
          (fun q => .var ⟨q.val, by omega⟩)
          (fun f => .var ⟨bev.fe.np + (p.toLean ⟨f.val, Nat.lt_of_lt_of_le f.isLt (Nat.le_add_right _ _)⟩).val,
            Nat.add_lt_add_left (Nat.lt_of_lt_of_eq (p.toLean ⟨f.val, Nat.lt_of_lt_of_le f.isLt (Nat.le_add_right _ _)⟩).isLt hArityNf) bev.fe.np⟩) i :
        (E₁.get .here).block.indexType Level.param s (fun q => .var ⟨q.val, by omega⟩)
          (fun i' => extMap P b syn bev (ev.is i')) i := by
    intro i
    obtain ⟨hiRd, hRdI⟩ := bev.reads.2.2.2.1 j cExp i
    have hDropEq : (syn.ret j cExp).spine.2.drop b.params = idxR := by
      have h1 : syn.P.length = b.params := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      rw [hRetSp, List.drop_append_of_le_length (by simp [OpenTermH.vars, h1])]
      simp [OpenTermH.vars, h1]
    let tI : OpenTerm := ((syn.ret j cExp).spine.2.drop b.params)[i.val]'hiRd
    have htI_mem : tI ∈ idxR := hDropEq ▸ List.getElem_mem hiRd
    have htI_sub : tI ∈ (syn.ret j cExp).spine.2 := List.mem_of_mem_drop (List.getElem_mem hiRd)
    have htI_cl : (OpenTerm.close bev.priv tI).ClosedAt 0 :=
      openTerm_close_closedAt bev.priv ((openTerm_closedAt_spine hRetCl).2 tI htI_sub)
    have htI_avP : tI.AvoidsPriv bev.priv := (avoidsPriv_spine hRetAv).2 tI htI_sub
    have ⟨htI_men, htI_indep⟩ := hIdxRClean tI htI_mem
    have htI_av := avoidsPriv_close_avoidsNames P b syn bev tI htI_avP htI_men
    have hTakeFull : (syn.fields j cExp).take ev.nf = syn.fields j cExp := by
      rw [bev.dims_ctor j cExp, List.take_length]
    have hNdFull : (syn.P.map Prod.fst ++ ((syn.fields j cExp).take ev.nf).map Prod.fst ++ []).Nodup := by
      simpa [hTakeFull] using hOpen.2.2.2.2.1
    have ⟨hFrCol, hPhiEq⟩ := ordLocalMap_spec P b syn bev hlay ev.nf le_rfl 0 ([] : List Nat) tI hNdFull
      (by rw [← bev.dims_ctor j cExp] at htI_indep; exact htI_indep)
    have hiExpTy := bev.fe.tele_to_exp (hRetSub_exp (Fin.natAdd bev.fe.np i))
    simp only [Fin.append_right] at hiExpTy
    have htk : teleTake (bev.ctor j cExp).Φ ev.nf le_rfl = ev.Φ := teleTake_full ev.Φ
    have hCleanI := clean_extMap_eq_collapse P b syn bev hlay ev.nf le_rfl
      (d := 0) (k := 0) (Δ := .nil) (Γ := I.params.map stepSig ++ extMapCtx P b syn bev ev.Φ)
      (ρ_exp := Subst.id) (σ_col := toPubPrefix ev ev.nf le_rfl)
      (φ₁ := localMapT (syn.P.map Prod.fst ++ (syn.fields j cExp).map Prod.fst) (bev.fe.np + ev.nf))
      (φ₂ := ordLocalMap ev ev.nf le_rfl 0 (syn.P.map Prod.fst ++ (syn.fields j cExp).map Prod.fst))
      (t := OpenTerm.close bev.priv tI) (e := ev.is i)
      (T := (((bev.fe.params ++ bev.fe.indices j).map (famAxPrefix P.ζ syn.universes.length (b.types.length + syn.registry.length))).get
        (Fin.natAdd bev.fe.np i)).subst (Fin.append (paramVars bev.fe.np (Nat.le_add_right _ _)) ev.is))
      hE₁ hΓFull_wf .nil
      (by
        have hEq : extMapCtx P b syn bev (bev.fe.paramsUp (b.types.length + syn.registry.length) ++ teleTake (bev.ctor j cExp).Φ ev.nf le_rfl ++ (.nil : Ctx (famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length)) syn.universes.length (bev.fe.np + ev.nf) (bev.fe.np + ev.nf))) =
            I.params.map stepSig ++ extMapCtx P b syn bev ev.Φ := by
          rw [htk, Tele.append_nil, extMapCtx, axMapCtx_append]; congr 1
          simp only [FormerEv.paramsUp, I, blockOf]
          exact axMapCtx_of_prefix stepSig (extTerm P b syn bev) bev.fe.params
        rw [hEq]; exact SubstWF.id hΓFull_wf)
      hSubFullOrd (fun _ hi => absurd hi (Nat.not_lt_zero _)) (fun _ hi => absurd hi (Nat.not_lt_zero _))
      htI_cl (by
        have hxs : syn.P.map Prod.fst ++ ((syn.fields j cExp).take ev.nf).map Prod.fst ++ [] =
            syn.P.map Prod.fst ++ (syn.fields j cExp).map Prod.fst := by rw [hTakeFull, List.append_nil]
        change Term.FreeOK _ _
        simpa only [hxs, Nat.add_zero] using hFrCol)
      (fun x v₁ v₂ h1 h2 => Or.inl (by
        have hxs : syn.P.map Prod.fst ++ ((syn.fields j cExp).take ev.nf).map Prod.fst ++ [] =
            syn.P.map Prod.fst ++ (syn.fields j cExp).map Prod.fst := by rw [hTakeFull, List.append_nil]
        exact hPhiEq x v₁ v₂ (by simpa only [hxs, Nat.add_zero] using h1) (by simpa only [hxs, Nat.add_zero] using h2)))
      htI_av (by rw [htk, Tele.append_nil]; exact hRdI.1)
      (by rw [htk, Tele.append_nil]; exact hiExpTy)
    simp only [Expr.subst_id] at hCleanI
    -- Identify RHS with `targetIndex ... fdsPub i`:
    have hTargetEq : (((axMap Sigs.Prefix.refl (collapseTerm P bev.fe) (ev.is i)).subst
          (collapseSubst P ev ev.nf le_rfl)).map stepSig).subst (toPubPrefix ev ev.nf le_rfl) =
        ((E₁.get .here).block.ctors s c).targetIndex Level.param
          (fun q => .var ⟨q.val, by omega⟩)
          (fun f => .var ⟨bev.fe.np + (p.toLean ⟨f.val, Nat.lt_of_lt_of_le f.isLt (Nat.le_add_right _ _)⟩).val,
            Nat.add_lt_add_left (Nat.lt_of_lt_of_eq (p.toLean ⟨f.val, Nat.lt_of_lt_of_le f.isLt (Nat.le_add_right _ _)⟩).isLt hArityNf) bev.fe.np⟩) i := by
      have hblk : (E₁.get .here).block = I.map stepSig := Entry.block_map (.inductive I) stepSig
      simp only [Ctor.targetIndex, hblk, Inductive.map, Ctor.map, I, blockOf, Expr.instL_param, collapseExpr]
      rw [Expr.map_rename, Expr.rename_subst]
      congr 1; funext v
      by_cases hvp : v.val < bev.fe.np
      · have hvLeft : Fin.cast (congrArg (bev.fe.np + ·) (congrArg List.length ev.ordBefore_full)) v =
            Fin.castAdd ev.ordFields.length ⟨v.val, hvp⟩ := Fin.ext rfl
        rw [Subst.precomp, hvLeft, Fin.append_left]
        simp [toPubPrefix, hvp]
      · simp only [Subst.precomp, toPubPrefix, hvp, ↓reduceDIte]
        have hfLt : v.val - bev.fe.np < (ev.ordBefore ev.nf).length := by omega
        have hEq1 := congrArg Fin.val (ordBefore_getElem_eq_ordFields ev ev.nf (v.val - bev.fe.np) hfLt).1
        have hfOrd : v.val - bev.fe.np < ev.ordFields.length := by rw [← ev.ordBefore_full]; exact hfLt
        have hvRight : Fin.cast (congrArg (bev.fe.np + ·) (congrArg List.length ev.ordBefore_full)) v =
            Fin.natAdd bev.fe.np ⟨v.val - bev.fe.np, hfOrd⟩ := Fin.ext (by simp; omega)
        rw [hvRight, Fin.append_right]
        have hpEq : (p.toLean ⟨v.val - bev.fe.np, Nat.lt_of_lt_of_le hfOrd (Nat.le_add_right _ _)⟩).val =
            (ev.ordFields[v.val - bev.fe.np]'hfOrd).val := by
          change (ev.stablePerm.toLean ⟨v.val - bev.fe.np, Nat.lt_of_lt_of_le hfOrd (Nat.le_add_right _ _)⟩).val = _
          simp only [CtorEv.stablePerm, Fin.val_cast, hfOrd, ↓reduceDIte]
        exact congrArg Expr.var (Fin.ext (by change bev.fe.np + ((ev.ordBefore ev.nf)[v.val - bev.fe.np]'hfLt).val = bev.fe.np + (p.toLean _).val; rw [hpEq, hEq1]))
    change E₁[I.params.map stepSig ++ extMapCtx P b syn bev ev.Φ] ⊢
      extMap P b syn bev (ev.is i) ≡
      (((axMap Sigs.Prefix.refl (collapseTerm P bev.fe) (ev.is i)).subst
          (collapseSubst P ev ev.nf le_rfl)).map stepSig).subst (toPubPrefix ev ev.nf le_rfl) : _ at hCleanI
    rw [hTargetEq] at hCleanI
    have hTyI := (allIndexType_of_substWF P b syn bev hlay j
      (fun q => .var ⟨q.val, by omega⟩)
      (fun i' => extMap P b syn bev (ev.is (i'.cast (blockSig_allNindices_toSortIdx P b syn bev j))))
      hRetSub_noRec (i.cast (by rw [toSortIdx_castAdd]))).mono (K₂ := .all) (fun _ _ _ => trivial)
    have hGoalTy : E₁.allIndexType .here Level.param (toSortIdx b.types.length syn.registry.length j)
          (fun q => .var ⟨q.val, by omega⟩)
          (fun i' => extMap P b syn bev (ev.is (i'.cast (blockSig_allNindices_toSortIdx P b syn bev j))))
          (i.cast (by rw [toSortIdx_castAdd])) =
        (E₁.get .here).block.indexType Level.param s (fun q => .var ⟨q.val, by omega⟩)
          (fun i' => extMap P b syn bev (ev.is i')) i := by
      have hgo : ∀ (s1 : (blockSig P b syn bev).SortIdx) (hs1 : s1 = .inl s),
          E₁.allIndexType .here Level.param s1 (fun q => .var ⟨q.val, by omega⟩)
            (fun i' => extMap P b syn bev (ev.is (i'.cast (by rw [hs1])))) (i.cast (by rw [hs1])) =
          (E₁.get .here).block.indexType Level.param s (fun q => .var ⟨q.val, by omega⟩)
            (fun i' => extMap P b syn bev (ev.is i')) i := by
        intro s1 hs1; subst hs1; rfl
      exact hgo _ (toSortIdx_castAdd b.types.length syn.registry.length s)
    rw [hGoalTy] at hTyI
    exact Defeq.retype hE₁ hΓFull_wf hCleanI hTyI
  have hpsFull : ∀ q : Fin (blockSig P b syn bev).nparams,
      E₁[I.params.map stepSig ++ extMapCtx P b syn bev ev.Φ] ⊢
        .var ⟨q.val, by omega⟩ :
        (E₁.get .here).block.paramType Level.param (fun q => .var ⟨q.val, by omega⟩) q := by
    intro q
    have h := (hRetSub_noRec (Fin.castAdd (bev.fe.nidx j) q)).mono (K₂ := .all) (fun _ _ _ => trivial)
    simp only [Fin.append_left] at h
    have htyEq : (((bev.fe.params ++ bev.fe.indices j).map stepSig).get (Fin.castAdd (bev.fe.nidx j) q)).subst
          (Fin.append (fun q : Fin bev.fe.np => .var ⟨q.val, by omega⟩)
            (fun i => extMap P b syn bev (ev.is i))) =
        (E₁.get .here).block.paramType Level.param (fun q => .var ⟨q.val, by omega⟩) q := by
      have hca : Fin.castAdd (bev.fe.nidx j) q = q.castLE (Nat.le_add_right _ _) := Fin.ext rfl
      rw [Ctx.map_append, hca, ctx_get_append_left]
      simp only [Inductive.paramType, hParamsEq, Ctx.get_eq_entry_rename _ _ q.val q.isLt rfl,
        Expr.rename_rename, Expr.rename_subst, Expr.instL_param]
      congr 1; funext v
      have hca2 : Ren.comp (Fin.castLE (Nat.le_add_right bev.fe.np (bev.fe.nidx j)))
          (fun slot : Var q.val => slot.castLE (Nat.le_of_lt q.isLt)) v =
          Fin.castAdd (bev.fe.nidx j) (v.castLE (Nat.le_of_lt q.isLt)) := Fin.ext rfl
      rw [Subst.precomp, hca2, Fin.append_left]
    rw [htyEq] at h
    exact h
  have hlvl : (E₁.get .here).block.level = bev.fe.level := rfl
  simpa only [Level.inst_id, hlvl] using Defeq.indDF hpsFull hIdxEq

private theorem prim_pubCtor_retConv (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn) {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length) :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let stepSig : P.ζ ⟶ P.ζ.snoc (.inductive (blockSig P b syn bev)) := .step .refl
    let j := Fin.castAdd syn.registry.length s
    let cExp := c.cast (bev.dims_prim_ctors s)
    let ev := bev.ctor j cExp
    let pubEv := bev.pubCtor s c
    let p := (blockDecor P b syn bev).ctorPerm (.inl s) c
    E₁[I.params.map stepSig ++ extMapCtx P b syn bev ev.Φ] ⊢
      (.ind .here s Level.param (fun q => .var ⟨q.val, Nat.lt_of_lt_of_le q.isLt (Nat.le_add_right _ _)⟩)
        (fun i => ((E₁.get .here).block.ctors s c).targetIndex Level.param
          (fun q => .var ⟨q.val, Nat.lt_of_lt_of_le q.isLt (Nat.le_add_right _ _)⟩)
          (fun f => .var ⟨bev.fe.np + (p.toLean ⟨f.val, Nat.lt_of_lt_of_le f.isLt (Nat.le_add_right _ _)⟩).val,
            Nat.add_lt_add_left ((p.toLean ⟨f.val, Nat.lt_of_lt_of_le f.isLt (Nat.le_add_right _ _)⟩).cast (blockSig_allCtorArity_inl P b syn bev s c)).isLt bev.fe.np⟩) i)) ≡
      (primMap P b syn bev ((famAxConst P.ζ syn.universes.length b.types.length s).apps
        (Fin.append (paramVars bev.fe.np (Nat.le_add_right _ _)) pubEv.isW))).rename
        (Fin.cast (congrArg (bev.fe.np + ·) (bev.nf_eq s c))) typ := by
  intro I E₁ stepSig j cExp ev pubEv p
  have hNp : (blockSig P b syn bev).nparams = bev.fe.np := rfl
  have ⟨_, hRetRest⟩ := prim_restore_ctxEquiv P b syn bev hlay s c
  have hRetPrim := (primMap_typeEq P b syn bev hRetRest).mono (K₂ := .all) (fun _ _ _ => trivial)
  have hCtxL : primMapCtx P b syn bev (bev.fe.paramsUp b.types.length ++ restoreMapCtx P b syn bev ev.Φ) =
      I.params.map stepSig ++ extMapCtx P b syn bev ev.Φ := by
    rw [primMapCtx, axMapCtx_append, ← primMapCtx, ← primMapCtx, primMapCtx_restoreMapCtx_eq_extMapCtx]
    congr 1; simp only [primMapCtx, FormerEv.paramsUp, I, blockOf]
    exact axMapCtx_of_prefix stepSig (primTerm P b syn bev) bev.fe.params
  rw [hCtxL, primMap_restoreMap_eq_extMap, primMap, ← axMap_rename] at hRetPrim
  have hRetSub_noRec : E₁[I.params.map stepSig ++ extMapCtx P b syn bev ev.Φ] ⊢[.noRec]
      Fin.append (fun q : Fin bev.fe.np => .var ⟨q.val, by omega⟩)
        (fun i => extMap P b syn bev (ev.is i)) ⊣
      Ctx.map stepSig (bev.fe.params ++ bev.fe.indices j) :=
    prim_pubCtor_retSub P b syn bev hlay s c
  have hBetaRet := (extTerm_apps_defeqNoRec P b syn bev hlay j
    (fun q => .var ⟨q.val, by omega⟩)
    (fun i => extMap P b syn bev (ev.is (i.cast (blockSig_allNindices_toSortIdx P b syn bev j))))
    hRetSub_noRec).mono (K₂ := .all) (fun _ _ _ => trivial)
  have hExtRetEq : extMap P b syn bev ((famAxConst P.ζ syn.universes.length (b.types.length + syn.registry.length) j).apps
        (Fin.append (paramVars bev.fe.np (Nat.le_add_right _ _)) ev.is)) =
      ((extTerm P b syn bev j Level.param).wkClosed).apps
        (Fin.append (fun q : Fin bev.fe.np => .var ⟨q.val, by omega⟩)
          (fun i => extMap P b syn bev (ev.is ((i.cast (blockSig_allNindices_toSortIdx P b syn bev j).symm).cast (blockSig_allNindices_toSortIdx P b syn bev j))))) := by
    rw [extMap, axMap_apps]; congr 1
    · unfold famAxConst
      exact axMap_const_fam stepSig (extTerm P b syn bev) j Level.param
    · funext v; cases v using Fin.addCases with
      | left q => rw [Fin.append_left, Fin.append_left]; rfl
      | right i => simp [Fin.append_right, extMap]
  have hIndCongr := prim_pubCtor_indCongr P b syn bev hlay s c
  have hSortJ : (E₁.get .here).block.sortType .here (toSortIdx b.types.length syn.registry.length j)
        Level.param (fun q => .var ⟨q.val, by omega⟩)
        (fun i => extMap P b syn bev (ev.is (i.cast (blockSig_allNindices_toSortIdx P b syn bev j)))) =
      .ind .here s Level.param (fun q => .var ⟨q.val, by omega⟩) (fun i => extMap P b syn bev (ev.is i)) := by
    have hgo : ∀ (s1 : (blockSig P b syn bev).SortIdx) (hs1 : s1 = .inl s),
        (E₁.get .here).block.sortType .here s1 Level.param (fun q => .var ⟨q.val, by omega⟩)
          (fun i => extMap P b syn bev (ev.is (i.cast (by rw [hs1])))) =
        .ind .here s Level.param (fun q => .var ⟨q.val, by omega⟩) (fun i => extMap P b syn bev (ev.is i)) := by
      intro s1 hs1; subst hs1; rfl
    exact hgo _ (toSortIdx_castAdd b.types.length syn.registry.length s)
  rw [← hExtRetEq, hSortJ] at hBetaRet
  exact (Relation.TransGen.single ⟨bev.fe.level, hIndCongr.symm.trans hBetaRet.symm⟩).trans hRetPrim

private theorem ctorHeadSpec_ret_rename_cast {ζ : Sigs} {ℓ : Nat} {ι : IndSig} (E : Env ζ)
    (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (ls : Fin ι.nlevels → Level ℓ)
    (p : Perm ((ι.ctors s c).nfields + (ι.ctors s c).nrecFields))
    (fields' : Ctx ζ ℓ ι.nparams (ι.nparams + ((ι.ctors s c).nfields + (ι.ctors s c).nrecFields)))
    {k : Nat} (h : (ι.ctors s c).nfields + (ι.ctors s c).nrecFields = k) :
    (ctorHeadSpec E η s c ls p fields').ret.rename (Fin.cast (congrArg (ι.nparams + ·) h)) =
      .ind η s ls (fun q => .var ⟨q.val, Nat.lt_of_lt_of_le q.isLt (Nat.le_add_right _ _)⟩)
        (fun i => ((E.get η).block.ctors s c).targetIndex ls
          (fun q => .var ⟨q.val, Nat.lt_of_lt_of_le q.isLt (Nat.le_add_right _ _)⟩)
          (fun f => .var ⟨ι.nparams + (p.toLean ⟨f.val, Nat.lt_of_lt_of_le f.isLt (Nat.le_add_right _ _)⟩).val,
            Nat.add_lt_add_left ((p.toLean ⟨f.val, Nat.lt_of_lt_of_le f.isLt (Nat.le_add_right _ _)⟩).cast h).isLt ι.nparams⟩) i) := by
  subst h
  exact Expr.rename_id _

/-- **Constructor signature equivalence (`blockOf_pubCtor_typeEq`):**
`(ctorHeadSpec E₁ .here s c Level.param (dec.ctorPerm (.inl s) c) (dec.srcFields (.inl s) c)).type`
is convertible in `E₁[.nil]` to `primMap (bev.pubCtor s c).ty`. -/
theorem blockOf_pubCtor_typeEq (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn) {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length) :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let dec := blockDecor P b syn bev
    E₁[.nil] ⊢
      (ctorHeadSpec E₁ .here s c Level.param (dec.ctorPerm (.inl s) c) (dec.srcFields (.inl s) c)).type ≡
      primMap P b syn bev (bev.pubCtor s c).ty typ := by
  intro I E₁ dec
  let stepSig : P.ζ ⟶ P.ζ.snoc (.inductive (blockSig P b syn bev)) := .step .refl
  let j := Fin.castAdd syn.registry.length s
  let cExp := c.cast (bev.dims_prim_ctors s)
  let ev := bev.ctor j cExp
  let pubEv := bev.pubCtor s c
  let p := dec.ctorPerm (.inl s) c
  let arity := (blockSig P b syn bev).allCtorArity (.inl s) c
  have hE₁ : EnvWF E₁ := blockOf_envWF P b syn bev hlay
  have hArityNf : arity = ev.nf := ev.ordFields_add_recFields
  have hParamsEq : (E₁.get .here).block.params = I.params.map stepSig := by
    change (I.map stepSig).params = I.params.map stepSig; rfl
  have hStageCtx : CtxEquiv E₁
      (I.params.map stepSig ++ extMapCtx P b syn bev ev.Φ)
      (I.params.map stepSig ++ (dec.srcFields (.inl s) c).castEnd (congrArg (bev.fe.np + ·) hArityNf)) := by
    have h1 := prim_ctxEquivNoRec P b syn bev hlay s c
    have hweaken : ∀ {n : Nat} {G₁ G₂ : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length 0 n},
        CtxEquivNoRec P.E I G₁ G₂ → CtxEquiv E₁ G₁ G₂ := by
      intro n G₁ G₂ h; induction h with
      | nil => exact .nil
      | snoc _ ht ih => exact .snoc ih (ht.mono (K₂ := .all) (fun _ _ _ => trivial))
    exact hweaken h1
  have hrfe := blockOf_primary_rowFieldExchange P b syn bev hlay s c
  have hPubWF := hrfe.1
  have hToPubWF := hrfe.2.2.1
  -- Step 1: `primMapCtx pubEv.cparams ≡ I.params.map stepSig`:
  have hCparamsEq : CtxEquiv E₁ (I.params.map stepSig) (primMapCtx P b syn bev pubEv.cparams) := by
    have hpubC : CtxEquiv bev.fe.pubEnv (bev.fe.paramsUp b.types.length) pubEv.cparams := by
      have hgo : ∀ (k : Nat) (hk : k ≤ bev.fe.np),
          CtxEquiv bev.fe.pubEnv (teleTake (closedTele (bev.fe.paramsUp b.types.length)) k hk)
            (teleTake (closedTele pubEv.cparams) k hk) := by
        intro k; induction k with
        | zero => intro _; rw [teleTake_zero, teleTake_zero]; exact .nil
        | succ k ihk =>
          intro hk
          rw [teleTake_succ _ ⟨k, hk⟩, teleTake_succ _ ⟨k, hk⟩]
          exact .snoc (ihk (Nat.le_of_succ_le hk)) (.single ⟨pubEv.uP ⟨k, hk⟩, (pubEv.cparams_conv ⟨k, hk⟩).symm⟩)
      have hfull := hgo bev.fe.np le_rfl
      rw [teleTake_full, teleTake_full] at hfull
      have hunc : ∀ {n₁ n₂ : Nat} (h : n₁ = n₂)
          (G₁ G₂ : Ctx (famAxSigs P.ζ syn.universes.length b.types.length) syn.universes.length 0 n₁),
          CtxEquiv bev.fe.pubEnv (G₁.castEnd h) (G₂.castEnd h) →
          CtxEquiv bev.fe.pubEnv G₁ G₂ := by
        intro _ _ h _ _ hc; subst h; exact hc
      exact hunc _ _ _ hfull
    have h1 := primMap_ctxEquiv P b syn bev hpubC
    have hL : primMapCtx P b syn bev (bev.fe.paramsUp b.types.length) = I.params.map stepSig := by
      simp only [primMapCtx, FormerEv.paramsUp, I, blockOf]
      exact axMapCtx_of_prefix stepSig (primTerm P b syn bev) bev.fe.params
    have hweaken : ∀ {n : Nat} {G₁ G₂ : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length 0 n},
        CtxEquivNoRec P.E I G₁ G₂ → CtxEquiv E₁ G₁ G₂ := by
      intro n G₁ G₂ h; induction h with
      | nil => exact .nil
      | snoc _ ht ih => exact .snoc ih (ht.mono (K₂ := .all) (fun _ _ _ => trivial))
    rw [hL] at h1; exact hweaken h1
  have hFullCtxEq : CtxEquiv E₁
      ((E₁.get .here).block.params{(Level.param : Fin syn.universes.length → Level syn.universes.length)} ++ dec.srcFields (.inl s) c)
      (primMapCtx P b syn bev pubEv.cparams ++ dec.srcFields (.inl s) c) := by
    rw [Ctx.instL_param, hParamsEq]
    have hgo : ∀ {m : Nat} (F' : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length bev.fe.np m),
        (E₁[I.params.map stepSig ++ F'] ⊢ ok) →
        CtxEquiv E₁ (I.params.map stepSig ++ F') (primMapCtx P b syn bev pubEv.cparams ++ F') := by
      intro m F'; induction F' with
      | nil => intro _; exact hCparamsEq
      | snoc F' A ih =>
        intro hok'; cases hok' with | snoc hwf hA => exact .snoc (ih hwf) (.single hA)
    exact hgo (dec.srcFields (.inl s) c) (hParamsEq ▸ hPubWF)
  -- Step 2: Compare return types in `pubCtx` (depth `bev.fe.np + arity`):
  have hNp : (blockSig P b syn bev).nparams = bev.fe.np := rfl
  have hRetConv : E₁[I.params.map stepSig ++ extMapCtx P b syn bev ev.Φ] ⊢
      (.ind .here s Level.param (fun q => .var ⟨q.val, Nat.lt_of_lt_of_le q.isLt (Nat.le_add_right _ _)⟩)
        (fun i => ((E₁.get .here).block.ctors s c).targetIndex Level.param
          (fun q => .var ⟨q.val, Nat.lt_of_lt_of_le q.isLt (Nat.le_add_right _ _)⟩)
          (fun f => .var ⟨bev.fe.np + (p.toLean ⟨f.val, Nat.lt_of_lt_of_le f.isLt (Nat.le_add_right _ _)⟩).val,
            Nat.add_lt_add_left ((p.toLean ⟨f.val, Nat.lt_of_lt_of_le f.isLt (Nat.le_add_right _ _)⟩).cast (blockSig_allCtorArity_inl P b syn bev s c)).isLt bev.fe.np⟩) i)) ≡
      (primMap P b syn bev ((famAxConst P.ζ syn.universes.length b.types.length s).apps
        (Fin.append (paramVars bev.fe.np (Nat.le_add_right _ _)) pubEv.isW))).rename
        (Fin.cast (congrArg (bev.fe.np + ·) (bev.nf_eq s c))) typ :=
    prim_pubCtor_retConv P b syn bev hlay s c
  -- Assemble the full Π conversion in `E₁[.nil]`:
  have hPubRetConv : E₁[(E₁.get .here).block.params{(Level.param : Fin syn.universes.length → Level syn.universes.length)} ++ dec.srcFields (.inl s) c] ⊢
      (ctorHeadSpec E₁ .here s c Level.param p (dec.srcFields (.inl s) c)).ret ≡
      (primMap P b syn bev ((famAxConst P.ζ syn.universes.length b.types.length s).apps
        (Fin.append (paramVars bev.fe.np (Nat.le_add_right _ _)) pubEv.isW))).rename
        (Fin.cast (congrArg (bev.fe.np + ·) ((bev.nf_eq s c).trans hArityNf.symm))) typ := by
    have h1 := typeEq_map_ctx (ctxEquiv_toRight hStageCtx) hRetConv
    rw [Ctx.instL_param, hParamsEq]
    have huncast : ∀ {n₁ n₂ : Nat} (hn : n₁ = n₂)
        (G₁ : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length 0 bev.fe.np)
        (G₂ : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length bev.fe.np n₁)
        (A B : Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length n₁),
        (E₁[G₁ ++ G₂.castEnd hn] ⊢ A.rename (Fin.cast hn) ≡ B.rename (Fin.cast hn) typ) →
        E₁[G₁ ++ G₂] ⊢ A ≡ B typ := by
      intro _ _ hn _ _ _ _ h; subst hn
      simpa only [Tele.castEnd, show Fin.cast (rfl : _ = _) = Ren.id from rfl, Expr.rename_id] using h
    apply huncast (congrArg (bev.fe.np + ·) hArityNf)
    have hL : ((ctorHeadSpec E₁ .here s c Level.param p (dec.srcFields (.inl s) c)).ret).rename
          (Fin.cast (congrArg (bev.fe.np + ·) hArityNf)) =
        .ind .here s Level.param (fun q => .var ⟨q.val, Nat.lt_of_lt_of_le q.isLt (Nat.le_add_right _ _)⟩)
          (fun i => ((E₁.get .here).block.ctors s c).targetIndex Level.param
            (fun q => .var ⟨q.val, Nat.lt_of_lt_of_le q.isLt (Nat.le_add_right _ _)⟩)
            (fun f => .var ⟨bev.fe.np + (p.toLean ⟨f.val, Nat.lt_of_lt_of_le f.isLt (Nat.le_add_right _ _)⟩).val,
              Nat.add_lt_add_left ((p.toLean ⟨f.val, Nat.lt_of_lt_of_le f.isLt (Nat.le_add_right _ _)⟩).cast hArityNf).isLt bev.fe.np⟩) i) :=
      ctorHeadSpec_ret_rename_cast E₁ .here s c Level.param p (dec.srcFields (.inl s) c) hArityNf
    have hR : ((primMap P b syn bev ((famAxConst P.ζ syn.universes.length b.types.length s).apps
          (Fin.append (paramVars bev.fe.np (Nat.le_add_right _ _)) pubEv.isW))).rename
          (Fin.cast (congrArg (bev.fe.np + ·) ((bev.nf_eq s c).trans hArityNf.symm)))).rename
          (Fin.cast (congrArg (bev.fe.np + ·) hArityNf)) =
        (primMap P b syn bev ((famAxConst P.ζ syn.universes.length b.types.length s).apps
          (Fin.append (paramVars bev.fe.np (Nat.le_add_right _ _)) pubEv.isW))).rename
          (Fin.cast (congrArg (bev.fe.np + ·) (bev.nf_eq s c))) := by
      rw [Expr.rename_rename]; rfl
    rw [hL, hR]; exact h1
  have hPiEq : E₁[.nil] ⊢
      ((E₁.get .here).block.params{(Level.param : Fin syn.universes.length → Level syn.universes.length)} ++ dec.srcFields (.inl s) c).pi
        (ctorHeadSpec E₁ .here s c Level.param p (dec.srcFields (.inl s) c)).ret ≡
      (primMapCtx P b syn bev pubEv.cparams ++ dec.srcFields (.inl s) c).pi
        ((primMap P b syn bev ((famAxConst P.ζ syn.universes.length b.types.length s).apps
          (Fin.append (paramVars bev.fe.np (Nat.le_add_right _ _)) pubEv.isW))).rename
          (Fin.cast (congrArg (bev.fe.np + ·) ((bev.nf_eq s c).trans hArityNf.symm)))) typ := by
    have h := ctxEquiv_pi_congr (Γ₀ := (.nil : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length 0 0))
      (by simpa only [Tele.nil_append] using hFullCtxEq)
      (by simpa only [Tele.nil_append, Ctx.instL_param] using hPubWF)
      (by simpa only [Tele.nil_append] using hPubRetConv)
    exact h
  have hRHS : (primMapCtx P b syn bev pubEv.cparams ++ dec.srcFields (.inl s) c).pi
        ((primMap P b syn bev ((famAxConst P.ζ syn.universes.length b.types.length s).apps
          (Fin.append (paramVars bev.fe.np (Nat.le_add_right _ _)) pubEv.isW))).rename
          (Fin.cast (congrArg (bev.fe.np + ·) ((bev.nf_eq s c).trans hArityNf.symm)))) =
      primMap P b syn bev pubEv.ty := by
    rw [pubEv.ty_shape]
    change (primMapCtx P b syn bev pubEv.cparams ++ dec.srcFields (.inl s) c).pi _ =
      axMap stepSig (primTerm P b syn bev) ((pubEv.cparams ++ pubEv.W).pi _)
    rw [axMap_pi, axMapCtx_append]
    have hpiCast : ∀ {n₁ n₂ : Nat} (hn : n₁ = n₂)
        (G₁ : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length 0 bev.fe.np)
        (G₂ : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length bev.fe.np n₁)
        (B : Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length n₁),
        (G₁ ++ G₂.castEnd hn).pi (B.rename (Fin.cast hn)) = (G₁ ++ G₂).pi B := by
      intro _ _ hn G₁ G₂ B; subst hn
      rw [show Fin.cast (rfl : _ = _) = Ren.id from rfl, Expr.rename_id]; rfl
    exact hpiCast (congrArg (bev.fe.np + ·) ((bev.nf_eq s c).trans hArityNf.symm))
      (primMapCtx P b syn bev pubEv.cparams) (primMapCtx P b syn bev pubEv.W)
      (primMap P b syn bev ((famAxConst P.ζ syn.universes.length b.types.length s).apps
        (Fin.append (paramVars bev.fe.np (Nat.le_add_right _ _)) pubEv.isW)))
  simpa only [HeadSpec.type, ctorHeadSpec, hRHS] using hPiEq

end Model
