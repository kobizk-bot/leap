import ModuleTheory.HeadTransport
import LeapRefinement.EndStatement.Syntax

/-!
# End-Statement Syntax & `ExprDenotes` Transport along Arbitrary `EnvMap`

Extends `Layered.Check.SigsEmb` to the end-statement reading layer (`Leap.EndStatement.Syntax`):
- `roleCoordMapHead`, `indBlockDecorMapHead`, `localTeleMapHead`;
- `BindingTableMap E₁ E₂ B₁ B₂ r`: structural compatibility between binding tables across an
  arbitrary `EnvMap E₁ E₂ r` (preserving `resolve`, `coord`, `indDecor`, `support`, and the
  private `PUnit` seed head);
- `genericProjOK_mapHead`, `telescopeProjOK_mapHead`, `canonicalProjTerm_mapHead`;
- `denoteCoord_mapHead`, `litC_mapHead`, `litN_mapHead`, `litL_mapHead`, `litS_mapHead`;
- `exprDenotes_mapHead`: forward transport of any `ExprDenotes` derivation (including
  `ExprDenotes.proj` with coordinated `TelescopeProjOK`) along an arbitrary `EnvMap`.
-/

set_option autoImplicit false

open CategoryTheory Metalean Metalean.Checker.Value Leap.EndStatement
open Aeneas.Std (U32)

namespace Layered.Check

/-! ### 3. `BindingTableMapAt`, `BindingTableMap`, `denoteCoord`, Literals, and `ExprDenotes.mapHead` -/

/-- Structural homomorphism between binding tables `B₁` (over `E₁`) and `B₂` (over `E₂`)
along an arbitrary `HeadRen r : HeadRen ζ₁ ζ₂` and an address placement map `φ : U32 → U32`
(covering distinct `U32` handles and relocated copies between writer and receiver). -/
def BindingTableMapAt {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    {pre₁ : punitEnv.as ⟶ E₁.as} {pre₂ : punitEnv.as ⟶ E₂.as}
    (B₁ : BindingTable E₁ pre₁) (B₂ : BindingTable E₂ pre₂)
    (r : HeadRen ζ₁ ζ₂) (φ : U32 → U32) : Prop :=
  r.apply ((Head.here : Head punitSigs (.inductive PUnit.sig)).map pre₁.sigs) =
    (Head.here : Head punitSigs (.inductive PUnit.sig)).map pre₂.sigs ∧
  (∀ n occ₁ rc₁, B₁.resolve n = some occ₁ → B₁.coord occ₁ = some rc₁ →
    ∃ occ₂, B₂.resolve (φ n) = some occ₂ ∧ B₂.coord occ₂ = some (roleCoordMapHead r rc₁)) ∧
  (∀ {ι : IndSig} (η : Head ζ₁ (.inductive ι)) (d : IndBlockDecor E₁ η),
    B₁.indDecor η = some d → B₂.indDecor (r.apply η) = some (indBlockDecorMapHead r d)) ∧
  (∀ k occ₁ rc₁, B₁.support k = some occ₁ → B₁.coord occ₁ = some rc₁ →
    ∃ occ₂, B₂.support k = some occ₂ ∧ B₂.coord occ₂ = some (roleCoordMapHead r rc₁))

/-- Structural homomorphism between binding tables `B₁` (over `E₁`) and `B₂` (over `E₂`)
along an arbitrary `HeadRen r : HeadRen ζ₁ ζ₂` with identity address placement (`φ = id`). -/
abbrev BindingTableMap {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    {pre₁ : punitEnv.as ⟶ E₁.as} {pre₂ : punitEnv.as ⟶ E₂.as}
    (B₁ : BindingTable E₁ pre₁) (B₂ : BindingTable E₂ pre₂) (r : HeadRen ζ₁ ζ₂) : Prop :=
  BindingTableMapAt B₁ B₂ r id

section DenoteMapHead

variable {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
  {pre₁ : punitEnv.as ⟶ E₁.as} {pre₂ : punitEnv.as ⟶ E₂.as}
  {ℓ : Nat} {ι : IndSig}

theorem denoteCoord_mapHead {r : HeadRen ζ₁ ζ₂} (hE : EnvMap E₁ E₂ r)
    {B₁ : BindingTable E₁ pre₁} {B₂ : BindingTable E₂ pre₂} {φ : U32 → U32}
    (hB : BindingTableMapAt B₁ B₂ r φ)
    {rc : RoleCoord (ζ := ζ₁)} {us : List (Level ℓ)} {t : Expr ζ₁ ℓ 0}
    (h : denoteCoord E₁ B₁ rc us = some t) :
    denoteCoord E₂ B₂ (roleCoordMapHead r rc) us = some (t.mapHead r) := by
  cases rc with
  | const k nl η =>
    simp only [denoteCoord, roleCoordMapHead, Option.map_eq_some_iff] at h ⊢
    obtain ⟨ls, hls, rfl⟩ := h
    exact ⟨ls, hls, rfl⟩
  | ind η s =>
    simp only [denoteCoord, roleCoordMapHead, Option.map_eq_some_iff] at h ⊢
    obtain ⟨ls, hls, rfl⟩ := h
    refine ⟨ls, hls, ?_⟩
    symm
    apply headSpec_term_mapHead r _ _ rfl
    · simp only [indHeadSpec, Ctx.mapHead_instL, Inductive.argTele, Ctx.mapHead_append,
        hE.get_block η, inductiveMapHead, Tele.castEnd]
    · simp [indHeadSpec]; rfl
  | ctor η s c =>
    simp only [denoteCoord, roleCoordMapHead, bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h ⊢
    obtain ⟨d, hd, ls, hls, rfl⟩ := h
    refine ⟨indBlockDecorMapHead r d, hB.2.2.1 η d hd, ls, hls, ?_⟩
    symm
    apply headSpec_term_mapHead r _ _ rfl
    · simp only [ctorHeadSpec, Ctx.mapHead_append, Ctx.mapHead_instL, hE.get_block η,
        inductiveMapHead, indBlockDecorMapHead, Tele.castEnd]
    · simp [ctorHeadSpec, indBlockDecorMapHead]; rfl
  | recr η s =>
    simp only [denoteCoord, roleCoordMapHead, bind, Option.bind_eq_some_iff,
      Option.pure_def] at h ⊢
    obtain ⟨d, hd, hrest⟩ := h
    refine ⟨indBlockDecorMapHead r d, hB.2.2.1 η d hd, ?_⟩
    have hrecTerm : ∀ (ls : Fin _ → Level ℓ) (l : Level ℓ),
        (recrHeadSpecWithPerm E₁ η s ls l d).term.mapHead r =
          (recrHeadSpecWithPerm E₂ (r.apply η) s ls l (indBlockDecorMapHead r d)).term := by
      intro ls l
      apply headSpec_term_mapHead r _ _ rfl
      · simpa [recrHeadSpecWithPerm, Tele.castEnd] using publicRecrTele_mapHead hE η s ls l d
      · simp only [recrHeadSpecWithPerm, Expr.mapHead]
        congr 1
        funext t c
        simp only [ctx_lam_mapHead, env_allCaseTele_mapHead hE, expr_apps_mapHead, Expr.mapHead]
        rfl
    change (if d.onlyProp = true then _ else _) = _ at hrest ⊢
    split at hrest
    · next hop =>
      simp only [hop, ↓reduceIte, Option.bind_eq_some_iff, Option.some.injEq] at hrest ⊢
      obtain ⟨ls, hls, rfl⟩ := hrest
      exact ⟨ls, hls, (hrecTerm ls .zero).symm⟩
    · next hop =>
      rw [ite_eq_right hop]
      cases us with
      | nil => cases hrest
      | cons l rest =>
        simp only [Option.bind_eq_some_iff, Option.some.injEq] at hrest ⊢
        obtain ⟨ls, hls, rfl⟩ := hrest
        exact ⟨ls, hls, (hrecTerm ls l).symm⟩
  | quotTy η =>
    simp only [denoteCoord, roleCoordMapHead, Option.map_eq_some_iff] at h ⊢
    obtain ⟨H, hH, rfl⟩ := h
    cases us with
    | nil => cases hH
    | cons u rest =>
      cases rest with
      | cons _ _ => cases hH
      | nil =>
        simp only [quotHeadSpec, Option.some.injEq] at hH ⊢
        subst hH
        exact ⟨_, rfl, by simp [HeadSpec.term, Quot.relType]⟩
  | quotMk η =>
    simp only [denoteCoord, roleCoordMapHead, Option.map_eq_some_iff] at h ⊢
    obtain ⟨H, hH, rfl⟩ := h
    cases us with
    | nil => cases hH
    | cons u rest =>
      cases rest with
      | cons _ _ => cases hH
      | nil =>
        simp only [quotHeadSpec, Option.some.injEq] at hH ⊢
        subst hH
        exact ⟨_, rfl, by simp [HeadSpec.term, Quot.relType]⟩
  | quotLift η =>
    simp only [denoteCoord, roleCoordMapHead, Option.map_eq_some_iff] at h ⊢
    obtain ⟨H, hH, rfl⟩ := h
    cases us with
    | nil => cases hH
    | cons u rest =>
      cases rest with
      | nil => cases hH
      | cons v rest2 =>
        cases rest2 with
        | cons _ _ => cases hH
        | nil =>
          simp only [quotHeadSpec, Option.some.injEq] at hH ⊢
          subst hH
          refine ⟨_, rfl, ?_⟩
          simp [HeadSpec.term, Quot.relType, Quot.compatType, hE.get_eqHead η]
          constructor <;> (funext i; fin_cases i <;> rfl)
  | quotInd η =>
    simp only [denoteCoord, roleCoordMapHead, Option.map_eq_some_iff] at h ⊢
    obtain ⟨H, hH, rfl⟩ := h
    cases us with
    | nil => cases hH
    | cons u rest =>
      cases rest with
      | cons _ _ => cases hH
      | nil =>
        simp only [quotHeadSpec, Option.some.injEq] at hH ⊢
        subst hH
        exact ⟨_, rfl, by simp [HeadSpec.term, Quot.relType, Quot.motiveType, Quot.minorType]⟩

theorem litC_mapHead {r : HeadRen ζ₁ ζ₂} (hE : EnvMap E₁ E₂ r)
    {B₁ : BindingTable E₁ pre₁} {B₂ : BindingTable E₂ pre₂} {φ : U32 → U32}
    (hB : BindingTableMapAt B₁ B₂ r φ)
    {k : Lean.Name} {us : List (Level ℓ)} {t : Expr ζ₁ ℓ 0}
    (h : litC E₁ B₁ k us = some t) :
    litC E₂ B₂ k us = some (t.mapHead r) := by
  simp only [litC, bind, Option.bind_eq_some_iff] at h ⊢
  obtain ⟨rc₁, ⟨occ₁, hs₁, hc₁⟩, hd₁⟩ := h
  obtain ⟨occ₂, hs₂, hc₂⟩ := hB.2.2.2 k occ₁ rc₁ hs₁ hc₁
  exact ⟨roleCoordMapHead r rc₁, ⟨occ₂, hs₂, hc₂⟩, denoteCoord_mapHead hE hB hd₁⟩

theorem litN_mapHead {r : HeadRen ζ₁ ζ₂} (hE : EnvMap E₁ E₂ r)
    {B₁ : BindingTable E₁ pre₁} {B₂ : BindingTable E₂ pre₂} {φ : U32 → U32}
    (hB : BindingTableMapAt B₁ B₂ r φ)
    {k : Nat} {t : Expr ζ₁ ℓ 0}
    (h : litN E₁ B₁ k = some t) :
    litN E₂ B₂ k = some (t.mapHead r) := by
  induction k generalizing t with
  | zero => exact litC_mapHead hE hB h
  | succ k ih =>
    simp only [litN, bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h ⊢
    obtain ⟨s, hs, n, hn, rfl⟩ := h
    exact ⟨s.mapHead r, litC_mapHead hE hB hs, n.mapHead r, ih hn, rfl⟩

theorem litL_mapHead {r : HeadRen ζ₁ ζ₂} (hE : EnvMap E₁ E₂ r)
    {B₁ : BindingTable E₁ pre₁} {B₂ : BindingTable E₂ pre₂} {φ : U32 → U32}
    (hB : BindingTableMapAt B₁ B₂ r φ)
    {cs : List Char} {t : Expr ζ₁ ℓ 0}
    (h : litL E₁ B₁ cs = some t) :
    litL E₂ B₂ cs = some (t.mapHead r) := by
  induction cs generalizing t with
  | nil =>
    simp only [litL, bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h ⊢
    obtain ⟨nil_, hnil, ch, hch, rfl⟩ := h
    exact ⟨nil_.mapHead r, litC_mapHead hE hB hnil, ch.mapHead r, litC_mapHead hE hB hch, rfl⟩
  | cons c cs ih =>
    simp only [litL, bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h ⊢
    obtain ⟨cons_, hcons, ch, hch, ofNat, hof, n, hn, tl, htl, rfl⟩ := h
    exact ⟨cons_.mapHead r, litC_mapHead hE hB hcons, ch.mapHead r, litC_mapHead hE hB hch,
      ofNat.mapHead r, litC_mapHead hE hB hof, n.mapHead r, litN_mapHead hE hB hn,
      tl.mapHead r, ih htl, rfl⟩

theorem litS_mapHead {r : HeadRen ζ₁ ζ₂} (hE : EnvMap E₁ E₂ r)
    {B₁ : BindingTable E₁ pre₁} {B₂ : BindingTable E₂ pre₂} {φ : U32 → U32}
    (hB : BindingTableMapAt B₁ B₂ r φ)
    {s : String} {t : Expr ζ₁ ℓ 0}
    (h : litS E₁ B₁ s = some t) :
    litS E₂ B₂ s = some (t.mapHead r) := by
  simp only [litS, bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h ⊢
  obtain ⟨ofL, hof, l, hl, rfl⟩ := h
  exact ⟨ofL.mapHead r, litC_mapHead hE hB hof, l.mapHead r, litL_mapHead hE hB hl, rfl⟩

/-- Structural syntax placement between writer node/level arenas `(nodes₁, levels₁)` and
receiver arenas `(nodes₂, levels₂)` under name placement `φ : U32 → U32`, node map
`nodeMap : U32 → U32`, and level map `levelMap : U32 → U32`. -/
def NodePlaced (nodes₁ nodes₂ : Nat → Option Kernel.expr_ast.Node)
    (φ nodeMap levelMap : U32 → U32) : Prop :=
  (∀ e idx, nodes₁ e.val = some (.Bound idx) → nodes₂ (nodeMap e).val = some (.Bound idx)) ∧
  (∀ e fv, nodes₁ e.val = some (.Free fv) → nodes₂ (nodeMap e).val = some (.Free fv)) ∧
  (∀ e l, nodes₁ e.val = some (.«Sort» l) → nodes₂ (nodeMap e).val = some (.«Sort» (levelMap l))) ∧
  (∀ e cname us, nodes₁ e.val = some (.Const cname us) →
    ∃ us₂, nodes₂ (nodeMap e).val = some (.Const (φ cname) us₂) ∧
      UniverseArgs.toList us₂ = (UniverseArgs.toList us).map levelMap) ∧
  (∀ e f a, nodes₁ e.val = some (.App f a) →
    nodes₂ (nodeMap e).val = some (.App (nodeMap f) (nodeMap a))) ∧
  (∀ e t b, nodes₁ e.val = some (.Lam t b) →
    nodes₂ (nodeMap e).val = some (.Lam (nodeMap t) (nodeMap b))) ∧
  (∀ e t b, nodes₁ e.val = some (.Pi t b) →
    nodes₂ (nodeMap e).val = some (.Pi (nodeMap t) (nodeMap b))) ∧
  (∀ e t v b, nodes₁ e.val = some (.Let t v b) →
    nodes₂ (nodeMap e).val = some (.Let (nodeMap t) (nodeMap v) (nodeMap b))) ∧
  (∀ e k, nodes₁ e.val = some (.Nat k) → nodes₂ (nodeMap e).val = some (.Nat k)) ∧
  (∀ e s, nodes₁ e.val = some (.Str s) → nodes₂ (nodeMap e).val = some (.Str s)) ∧
  (∀ e owner idx s, nodes₁ e.val = some (.Proj owner idx s) →
    nodes₂ (nodeMap e).val = some (.Proj (φ owner) idx (nodeMap s)))

theorem nodePlaced_id (nodes : Nat → Option Kernel.expr_ast.Node) :
    NodePlaced nodes nodes id id id :=
  ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ us h => ⟨us, h, by simp⟩,
   fun _ _ _ h => h, fun _ _ _ h => h, fun _ _ _ h => h, fun _ _ _ _ h => h,
   fun _ _ h => h, fun _ _ h => h, fun _ _ _ _ h => h⟩

/-- **Placed forward transport of `ExprDenotes` along an arbitrary `EnvMap` and address/syntax
placement `(φ, nodeMap, levelMap)` (including distinct receiver `U32` handles, relocated copies,
and `ExprDenotes.proj` / `TelescopeProjOK`).** -/
theorem exprDenotes_mapHead_placed {r : HeadRen ζ₁ ζ₂} (hE : EnvMap E₁ E₂ r)
    {K₁ : HeadRuleSet ζ₁} {K₂ : HeadRuleSet ζ₂} (hK : MapsToHeadRen K₁ r K₂)
    {B₁ : BindingTable E₁ pre₁} {B₂ : BindingTable E₂ pre₂} {φ nodeMap levelMap : U32 → U32}
    (hB : BindingTableMapAt B₁ B₂ r φ)
    {nodes₁ nodes₂ : Nat → Option Kernel.expr_ast.Node}
    {levels₁ levels₂ : Nat → Option Kernel.level_ast.Univ}
    {ps : List Aeneas.Std.U32} {hnodup : ps.Nodup}
    (hNodes : NodePlaced nodes₁ nodes₂ φ nodeMap levelMap)
    (hUniv : ∀ l u, UnivDenotes levels₁ ps hnodup l u → UnivDenotes levels₂ ps hnodup (levelMap l) u)
    {n m : Nat} {Ξ : LocalContext ζ₁ ps.length n m} {φ_var : Aeneas.Std.U32 → Option (Var n)}
    {e : Aeneas.Std.U32} {t : Expr ζ₁ ps.length n}
    (h : ExprDenotes E₁ K₁ B₁ nodes₁ levels₁ ps hnodup Ξ φ_var e t) :
    ExprDenotes E₂ K₂ B₂ nodes₂ levels₂ ps hnodup (localTeleMapHead r Ξ) φ_var (nodeMap e) (t.mapHead r) := by
  induction h with
  | bound hlt hn => exact .bound hlt (hNodes.1 _ _ hn)
  | free hn hφ => exact .free (hNodes.2.1 _ _ hn) hφ
  | sort hn hu => exact .sort (hNodes.2.2.1 _ _ hn) (hUniv _ _ hu)
  | const hn hres hco hus hden =>
    obtain ⟨us₂, hn₂, husEq⟩ := hNodes.2.2.2.1 _ _ _ hn
    obtain ⟨occ₂, hres₂, hco₂⟩ := hB.2.1 _ _ _ hres hco
    have hus₂ := List.forall₂_map_left_iff.mpr (hus.imp fun _ _ hu => hUniv _ _ hu)
    rw [← husEq] at hus₂
    rw [expr_wkClosed_mapHead]
    exact .const hn₂ hres₂ hco₂ hus₂ (denoteCoord_mapHead hE hB hden)
  | app hn _ _ ihf iha => exact .app (hNodes.2.2.2.2.1 _ _ _ hn) ihf iha
  | lam hn _ _ iht ihb => exact .lam (hNodes.2.2.2.2.2.1 _ _ _ hn) iht ihb
  | pi hn _ _ iht ihb => exact .pi (hNodes.2.2.2.2.2.2.1 _ _ _ hn) iht ihb
  | letE hn _ _ _ iht ihv ihb => exact .letE (hNodes.2.2.2.2.2.2.2.1 _ _ _ _ hn) iht ihv ihb
  | natLit hn hlit =>
    rw [expr_wkClosed_mapHead]
    exact .natLit (hNodes.2.2.2.2.2.2.2.2.1 _ _ hn) (litN_mapHead hE hB hlit)
  | strLit hn hlit =>
    rw [expr_wkClosed_mapHead]
    exact .strLit (hNodes.2.2.2.2.2.2.2.2.2.1 _ _ hn) (litS_mapHead hE hB hlit)
  | @proj ι η n m Ξ φ_var e owner idx s s' occ sSort c hi ls v ps_raw fieldIdx d
      hn hres hco hdec hcun hlt hfi _ hty hstage htp ihs =>
    obtain ⟨occ₂, hres₂, hco₂⟩ := hB.2.1 owner occ (.ind η sSort) hres hco
    have hdec₂ := hB.2.2.1 η d hdec
    have hty' := defeqR_mapHead hE hK hty
    rw [← localTeleMapHead_toCtx r Ξ] at hty'
    simp only [Expr.mapHead_subst, Expr.mapHead, ← localTeleMapHead_letSubst r Ξ] at hty'
    have hty'' : E₂[(localTeleMapHead r Ξ).toCtx] ⊢[K₂]
        (s'.mapHead r).subst (localTeleMapHead r Ξ).letSubst :
        .ind (r.apply η) sSort ls (fun p => ((ps_raw p).mapHead r).subst (localTeleMapHead r Ξ).letSubst)
          hi.elim := by
      have hhi : (fun i => (hi.elim i : Expr ζ₁ ps.length m).mapHead r) = hi.elim :=
        funext fun i => hi.elim i
      simpa only [hhi] using hty'
    have hstage₂ : StageOwnerOK K₂ (r.apply η) := fun k => hK η k (hstage k)
    have htp₂ : TelescopeProjOK E₂ (r.apply η) (Head.here.map pre₂.sigs) sSort c hi ls v
        ((indBlockDecorMapHead (E₂ := E₂) r d).ctorPerm (.inl sSort) c)
        ((indBlockDecorMapHead (E₂ := E₂) r d).srcFields (.inl sSort) c) ⟨idx.val, hlt⟩ := by
      rw [← hB.1]
      exact telescopeProjOK_mapHead hE htp
    have hcan := canonicalProjTerm_mapHead hE η (Head.here.map pre₁.sigs) hi ls v ps_raw fieldIdx s'
    rw [hB.1] at hcan
    rw [hcan]
    exact .proj (hNodes.2.2.2.2.2.2.2.2.2.2 _ _ _ _ hn) hres₂ hco₂ hdec₂ hcun hlt hfi ihs hty'' hstage₂ htp₂

/-- **Forward transport of `ExprDenotes` along an arbitrary `EnvMap` (identity placement `φ = id`).** -/
theorem exprDenotes_mapHead {r : HeadRen ζ₁ ζ₂} (hE : EnvMap E₁ E₂ r)
    {K₁ : HeadRuleSet ζ₁} {K₂ : HeadRuleSet ζ₂} (hK : MapsToHeadRen K₁ r K₂)
    {B₁ : BindingTable E₁ pre₁} {B₂ : BindingTable E₂ pre₂} (hB : BindingTableMap B₁ B₂ r)
    {nodes : Nat → Option Kernel.expr_ast.Node}
    {levels : Nat → Option Kernel.level_ast.Univ}
    {ps : List Aeneas.Std.U32} {hnodup : ps.Nodup}
    {n m : Nat} {Ξ : LocalContext ζ₁ ps.length n m} {φ : Aeneas.Std.U32 → Option (Var n)}
    {e : Aeneas.Std.U32} {t : Expr ζ₁ ps.length n}
    (h : ExprDenotes E₁ K₁ B₁ nodes levels ps hnodup Ξ φ e t) :
    ExprDenotes E₂ K₂ B₂ nodes levels ps hnodup (localTeleMapHead r Ξ) φ e (t.mapHead r) :=
  exprDenotes_mapHead_placed hE hK hB (nodePlaced_id nodes) (fun _ _ hu => hu) h

end DenoteMapHead


end Layered.Check
