module

public import Model.Syntax
public import SessionTheory.Transport

/-!
# Reading trees in an environment

`Roles`, `Roles.denote`, `Roles.head`, `Roles.litN`, `Roles.litS`, `ULevel.Denotes`, `Reads`,
`TypedReads`, the projection companion `ProjTeleOK`, lifting along an environment prefix, and
uniqueness of readings on projection-free trees.
-/

@[expose] public section

namespace Model

open Metalean Metalean.Checker.Value CategoryTheory Leap.EndStatement Layered.Check
open Leap.SessionTheory (PropProjTelescopeOK propProjTelescopeOK_map)

/-! ### Roles -/

/-- Which head and role each row name has, and each inductive head's public decoration. -/
structure Roles {ζ : Sigs} (E : Env ζ) (pre : punitEnv.as ⟶ E.as) where
  coord : Name → Option (RoleCoord (ζ := ζ))
  indDecor : ∀ {ι} (η : Head ζ (.inductive ι)), Option (IndBlockDecor E η)
  coordInj : ∀ n₁ n₂ rc, coord n₁ = some rc → coord n₂ = some rc → n₁ = n₂
  seedPriv : ∀ n rc, coord n = some rc →
    rc.entryIndex ≠ ((Head.here : Head punitSigs (.inductive PUnit.sig)).map pre.sigs).position

/-- Denotation of a `RoleCoord` at universe arguments `us`; `none` on a missing decoration or a
wrong level arity. -/
noncomputable def Roles.denote {ζ : Sigs} {E : Env ζ} {pre : punitEnv.as ⟶ E.as}
    (ρ : Roles E pre) {ℓ : Nat} (rc : RoleCoord (ζ := ζ)) (us : List (Level ℓ)) :
    Option (Expr ζ ℓ 0) :=
  match rc with
  | .const _ nl η =>
    (listToFinFun us nl).map (.const η)
  | .ind (ι := ι) η s =>
    (listToFinFun us ι.nlevels).map fun ls => (indHeadSpec E η s ls).term
  | .ctor (ι := ι) η s c => do
    let d ← ρ.indDecor η
    let ls ← listToFinFun us ι.nlevels
    pure (ctorHeadSpec E η s c ls (d.ctorPerm (.inl s) c) (d.srcFields (.inl s) c){ls}).term
  | .recr (ι := ι) η s => do
    let d ← ρ.indDecor η
    if d.onlyProp then
      let ls ← listToFinFun us ι.nlevels
      pure (recrHeadSpecWithPerm E η s ls .zero d).term
    else
      match us with
      | l :: rest =>
        let ls ← listToFinFun rest ι.nlevels
        pure (recrHeadSpecWithPerm E η s ls l d).term
      | [] => none
  | .quotTy η => (quotHeadSpec E η .type us).map HeadSpec.term
  | .quotMk η => (quotHeadSpec E η .mk us).map HeadSpec.term
  | .quotLift η => (quotHeadSpec E η .lift us).map HeadSpec.term
  | .quotInd η => (quotHeadSpec E η .ind us).map HeadSpec.term

/-- The head term of the row named `n` at levels `us`. -/
noncomputable def Roles.head {ζ : Sigs} {E : Env ζ} {pre : punitEnv.as ⟶ E.as}
    (ρ : Roles E pre) {ℓ : Nat} (n : Name) (us : List (Level ℓ)) : Option (Expr ζ ℓ 0) :=
  ρ.coord n >>= fun rc => ρ.denote rc us

/-- Named Peano expansion of natural literal `k`. -/
noncomputable def Roles.litN {ζ : Sigs} {E : Env ζ} {pre : punitEnv.as ⟶ E.as}
    (ρ : Roles E pre) {ℓ : Nat} : Nat → Option (Expr ζ ℓ 0)
  | 0 => ρ.head `Nat.zero List.nil
  | k + 1 => do
    let s ← ρ.head `Nat.succ List.nil
    let n ← ρ.litN k
    pure (.app s n)

/-- Named `List Char` expansion of a Unicode scalar list. -/
noncomputable def Roles.litL {ζ : Sigs} {E : Env ζ} {pre : punitEnv.as ⟶ E.as}
    (ρ : Roles E pre) {ℓ : Nat} : List Char → Option (Expr ζ ℓ 0)
  | [] => do
    let nil_ ← ρ.head `List.nil ([Level.zero])
    let ch ← ρ.head `Char List.nil
    pure (.app nil_ ch)
  | c :: cs => do
    let cons_ ← ρ.head `List.cons ([Level.zero])
    let ch ← ρ.head `Char List.nil
    let ofNat ← ρ.head `Char.ofNat List.nil
    let n ← ρ.litN c.toNat
    let tl ← ρ.litL cs
    pure (.app (.app (.app cons_ ch) (.app ofNat n)) tl)

/-- Named `String.ofList (L(text.toList))` expansion of string literal `text`. -/
noncomputable def Roles.litS {ζ : Sigs} {E : Env ζ} {pre : punitEnv.as ⟶ E.as}
    (ρ : Roles E pre) {ℓ : Nat} (text : String) : Option (Expr ζ ℓ 0) := do
  let ofL ← ρ.head `String.ofList List.nil
  let l ← ρ.litL text.toList
  pure (.app ofL l)

/-! ### Levels -/

/-- A level tree over the ordered parameters `ps` is the level `u`. -/
inductive ULevel.Denotes (ps : List Name) : ULevel → Level ps.length → Prop where
  | zero : Denotes ps .zero .zero
  | succ {l u} : Denotes ps l u → Denotes ps (.succ l) (.succ u)
  | max {a b u v} : Denotes ps a u → Denotes ps b v → Denotes ps (.max a b) (.max u v)
  | imax {a b u v} : Denotes ps a u → Denotes ps b v → Denotes ps (.imax a b) (.imax u v)
  | param (i : Fin ps.length) : Denotes ps (.param ps[i]) (.param i)

theorem ULevel.Denotes.det {ps : List Name} (hnd : ps.Nodup) {l : ULevel}
    {u₁ u₂ : Level ps.length} (h₁ : ULevel.Denotes ps l u₁) (h₂ : ULevel.Denotes ps l u₂) :
    u₁ = u₂ := by
  induction h₁ generalizing u₂ with
  | zero => cases h₂; rfl
  | succ _ ih =>
    cases h₂ with
    | succ h₂' => rw [ih h₂']
  | max _ _ ih₁ ih₂ =>
    cases h₂ with
    | max ha hb => rw [ih₁ ha, ih₂ hb]
  | imax _ _ ih₁ ih₂ =>
    cases h₂ with
    | imax ha hb => rw [ih₁ ha, ih₂ hb]
  | param i =>
    generalize h : ULevel.param ps[i] = l' at h₂
    cases h₂ with
    | param j =>
      injection h with heq
      have hij : i = j := Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp heq)
      rw [hij]
    | _ => cases h

theorem ULevel.Denotes.list_det {ps : List Name} (hnd : ps.Nodup) :
    ∀ {us : List ULevel} {ls₁ ls₂ : List (Level ps.length)},
      List.Forall₂ (ULevel.Denotes ps) us ls₁ →
      List.Forall₂ (ULevel.Denotes ps) us ls₂ → ls₁ = ls₂
  | [], [], [], .nil, .nil => rfl
  | _ :: _, _ :: _, _ :: _, .cons h₁ t₁, .cons h₂ t₂ => by
    rw [ULevel.Denotes.det hnd h₁ h₂, ULevel.Denotes.list_det hnd t₁ t₂]

/-- Direct semantic evaluation of a `ULevel` tree under an assignment to parameter names. -/
def ULevel.eval (φ : Name → Nat) : ULevel → Nat
  | .zero => 0
  | .succ l => l.eval φ + 1
  | .max a b => Nat.max (a.eval φ) (b.eval φ)
  | .imax a b => if b.eval φ = 0 then 0 else Nat.max (a.eval φ) (b.eval φ)
  | .param n => φ n

/-! ### Reading a term tree -/

/-- Lift a query free-variable map under one additional local binder. -/
def liftFree {n : Nat} (φ : Nat → Option (Var n)) : Nat → Option (Var (n + 1)) :=
  fun f => (φ f).map Fin.castSucc

/-- The tree `t` reads as `e`, under universe parameters `ps`, the local telescope `Ξ`, and the
query's free-variable map `φ` (empty for a declaration), at the rule set `R`. -/
inductive Reads {ζ : Sigs} (E : Env ζ) (R : HeadRuleSet ζ) {pre : punitEnv.as ⟶ E.as}
    (ρ : Roles E pre) (ps : List Name) (hnd : ps.Nodup) :
    {n m : Nat} → LocalContext ζ ps.length n m → (Nat → Option (Var n)) →
    Term → Expr ζ ps.length n → Prop where
  | bound {n m : Nat} {Ξ : LocalContext ζ ps.length n m} {φ} {i : Nat} (h : i < n) :
      Reads E R ρ ps hnd Ξ φ (.bound i) (.var ⟨n - 1 - i, by omega⟩)
  | free {n m : Nat} {Ξ : LocalContext ζ ps.length n m} {φ} {i : Nat} {v : Var n} :
      φ i = some v → Reads E R ρ ps hnd Ξ φ (.free i) (.var v)
  | sort {n m : Nat} {Ξ : LocalContext ζ ps.length n m} {φ} {l u} :
      ULevel.Denotes ps l u → Reads E R ρ ps hnd Ξ φ (.sort l) (.sort u)
  | const {n m : Nat} {Ξ : LocalContext ζ ps.length n m} {φ} {c us ls t} :
      List.Forall₂ (ULevel.Denotes ps) us ls → ρ.head c ls = some t →
      Reads E R ρ ps hnd Ξ φ (.const c us) t.wkClosed
  | app {n m : Nat} {Ξ : LocalContext ζ ps.length n m} {φ} {f a f' a'} :
      Reads E R ρ ps hnd Ξ φ f f' → Reads E R ρ ps hnd Ξ φ a a' →
      Reads E R ρ ps hnd Ξ φ (.app f a) (.app f' a')
  | lam {n m : Nat} {Ξ : LocalContext ζ ps.length n m} {φ} {d b d' b'} :
      Reads E R ρ ps hnd Ξ φ d d' →
      Reads E R ρ ps hnd (Ξ.snocVar d') (liftFree φ) b b' →
      Reads E R ρ ps hnd Ξ φ (.lam d b) (.lam d' b')
  | pi {n m : Nat} {Ξ : LocalContext ζ ps.length n m} {φ} {d b d' b'} :
      Reads E R ρ ps hnd Ξ φ d d' →
      Reads E R ρ ps hnd (Ξ.snocVar d') (liftFree φ) b b' →
      Reads E R ρ ps hnd Ξ φ (.pi d b) (.forallE d' b')
  | letE {n m : Nat} {Ξ : LocalContext ζ ps.length n m} {φ} {ty v b ty' v' b'} :
      Reads E R ρ ps hnd Ξ φ ty ty' → Reads E R ρ ps hnd Ξ φ v v' →
      Reads E R ρ ps hnd (Ξ.snocLet ty' v') (liftFree φ) b b' →
      Reads E R ρ ps hnd Ξ φ (.letE ty v b) (.letE ty' v' b')
  | natLit {n m : Nat} {Ξ : LocalContext ζ ps.length n m} {φ} {k t} :
      ρ.litN k = some t → Reads E R ρ ps hnd Ξ φ (.natLit k) t.wkClosed
  | strLit {n m : Nat} {Ξ : LocalContext ζ ps.length n m} {φ} {s t} :
      ρ.litS s = some t → Reads E R ρ ps hnd Ξ φ (.strLit s) t.wkClosed
  | proj {ι : IndSig} {η : Head ζ (.inductive ι)} {n m : Nat}
      {Ξ : LocalContext ζ ps.length n m} {φ} {owner idx s s' sSort c hi ls v ps_raw fieldIdx d} :
      ρ.coord owner = some (.ind η sSort) →
      ρ.indDecor η = some d → (∀ c' : Fin (ι.nctors sSort), c' = c) →
      (hlt : idx < ι.allCtorArity (.inl sSort) c) →
      fieldIdx = splitFields ((d.ctorPerm (.inl sSort) c).toMeta ⟨idx, hlt⟩) →
      Reads E R ρ ps hnd Ξ φ s s' →
      E[Ξ.toCtx] ⊢[R] s'.subst Ξ.letSubst :
        .ind η sSort ls (fun p => (ps_raw p).subst Ξ.letSubst) hi.elim →
      StageOwnerOK R η →
      TelescopeProjOK E η (Head.here.map pre.sigs) sSort c hi ls v
        (d.ctorPerm (.inl sSort) c) (d.srcFields (.inl sSort) c) ⟨idx, hlt⟩ →
      Reads E R ρ ps hnd Ξ φ (.proj owner idx s)
        (canonicalProjTerm E η (Head.here.map pre.sigs) sSort c hi ls v ps_raw fieldIdx s')

/-- `t` reads as `r`, `r` has type `T`, and every other reading of `t` is convertible to `r`
at `T`. -/
def TypedReads {ζ : Sigs} (E : Env ζ) (R : HeadRuleSet ζ) {pre : punitEnv.as ⟶ E.as}
    (ρ : Roles E pre) (ps : List Name) (hnd : ps.Nodup)
    {n m : Nat} (Ξ : LocalContext ζ ps.length n m) (φ : Nat → Option (Var n))
    (t : Term) (r : Expr ζ ps.length n) (T : Expr ζ ps.length m) : Prop :=
  let rd := Reads E R ρ ps hnd Ξ φ
  let σ := Ξ.letSubst
  rd t r ∧ (E[Ξ.toCtx] ⊢[R] r.subst σ : T) ∧
    ∀ r', rd t r' → (E[Ξ.toCtx] ⊢[R] r.subst σ ≡ r'.subst σ : T)

theorem TypedReads.typing_nil {ζ : Sigs} {E : Env ζ} {R : HeadRuleSet ζ} {pre : punitEnv.as ⟶ E.as}
    {ρ : Roles E pre} {ps : List Name} {hnd : ps.Nodup} {φ : Nat → Option (Var 0)}
    {t : Term} {r T : Expr ζ ps.length 0}
    (h : TypedReads E R ρ ps hnd .nil φ t r T) : E[.nil] ⊢[R] r : T := by
  have hσ : (LocalContext.nil : LocalContext ζ ps.length 0 0).letSubst = Subst.id :=
    funext fun v => v.elim0
  simpa [LocalContext.toCtx, hσ] using h.2.1

/-! ### Projection companion -/

/-- Tree-level companion to `Reads` recording `PropProjTelescopeOK` at every projection node. -/
inductive ProjTeleOK {ζ : Sigs} (E : Env ζ) {pre : punitEnv.as ⟶ E.as} (ρ : Roles E pre) :
    {ℓ n : Nat} → Term → Expr ζ ℓ n → Prop where
  | bound {ℓ n idx v} : ProjTeleOK E ρ (.bound idx) (.var (ℓ := ℓ) (n := n) v)
  | free {ℓ n fv v} : ProjTeleOK E ρ (.free fv) (.var (ℓ := ℓ) (n := n) v)
  | sort {ℓ n l u} : ProjTeleOK E ρ (.sort l) (.sort (ζ := ζ) (ℓ := ℓ) (n := n) u)
  | const {ℓ n cname us t} : ProjTeleOK E ρ (.const cname us) (t : Expr ζ ℓ n)
  | natLit {ℓ n k t} : ProjTeleOK E ρ (.natLit k) (t : Expr ζ ℓ n)
  | strLit {ℓ n s t} : ProjTeleOK E ρ (.strLit s) (t : Expr ζ ℓ n)
  | app {ℓ n f a f' a'} :
      ProjTeleOK E ρ f f' → ProjTeleOK E ρ a a' →
      ProjTeleOK E ρ (.app f a) (.app (ℓ := ℓ) (n := n) f' a')
  | lam {ℓ n d b d' b'} :
      ProjTeleOK E ρ d d' → ProjTeleOK E ρ b b' →
      ProjTeleOK E ρ (.lam d b) (.lam (ℓ := ℓ) (n := n) d' b')
  | pi {ℓ n d b d' b'} :
      ProjTeleOK E ρ d d' → ProjTeleOK E ρ b b' →
      ProjTeleOK E ρ (.pi d b) (.forallE (ℓ := ℓ) (n := n) d' b')
  | letE {ℓ n ty v b ty' v' b'} :
      ProjTeleOK E ρ ty ty' → ProjTeleOK E ρ v v' → ProjTeleOK E ρ b b' →
      ProjTeleOK E ρ (.letE ty v b) (.letE (ℓ := ℓ) (n := n) ty' v' b')
  | proj {ι : IndSig} {η : Head ζ (.inductive ι)} {ℓ n owner idx s s' sSort c hi ls v
      ps_raw fieldIdx dec} :
      ρ.coord owner = some (.ind η sSort) →
      ρ.indDecor η = some dec → (∀ c' : Fin (ι.nctors sSort), c' = c) →
      (hlt : idx < ι.allCtorArity (.inl sSort) c) →
      fieldIdx = splitFields ((dec.ctorPerm (.inl sSort) c).toMeta ⟨idx, hlt⟩) →
      ProjTeleOK E ρ s s' →
      PropProjTelescopeOK E (pre := pre) η sSort c hi ls dec idx →
      ProjTeleOK E ρ (.proj owner idx s)
        (canonicalProjTerm E η (Head.here.map pre.sigs) sSort c hi ls v ps_raw fieldIdx
          (ℓ := ℓ) (n := n) s')

/-- Every `Reads` derivation carries `ProjTeleOK` directly from `TelescopeProjOK`. -/
theorem Reads.projTeleOK {ζ : Sigs} {E : Env ζ} {R : HeadRuleSet ζ} {pre : punitEnv.as ⟶ E.as}
    {ρ : Roles E pre} {ps : List Name} {hnd : ps.Nodup} {n m : Nat}
    {Ξ : LocalContext ζ ps.length n m} {φ : Nat → Option (Var n)}
    {t : Term} {e : Expr ζ ps.length n} (h : Reads E R ρ ps hnd Ξ φ t e) :
    ProjTeleOK E ρ t e := by
  induction h with
  | bound _ => exact .bound
  | free _ => exact .free
  | sort _ => exact .sort
  | const _ _ => exact .const
  | app _ _ ihf iha => exact .app ihf iha
  | lam _ _ ihd ihb => exact .lam ihd ihb
  | pi _ _ ihd ihb => exact .pi ihd ihb
  | letE _ _ _ iht ihv ihb => exact .letE iht ihv ihb
  | natLit _ => exact .natLit
  | strLit _ => exact .strLit
  | proj hco hdec huniq hlt hfi _ _ _ hgp ihs =>
    exact .proj hco hdec huniq hlt hfi ihs hgp.2

/-! ### Lifting roles and readings along an environment prefix -/

/-- `ρ₁` extends `ρ₀` along an environment prefix `ext : E₀.as ⟶ E₁.as`. -/
structure Roles.Extends {ζ₀ ζ₁ : Sigs} {E₀ : Env ζ₀} {E₁ : Env ζ₁}
    {pre₀ : punitEnv.as ⟶ E₀.as} {pre₁ : punitEnv.as ⟶ E₁.as}
    (ρ₀ : Roles E₀ pre₀) (ρ₁ : Roles E₁ pre₁) (ext : E₀.as ⟶ E₁.as) : Prop where
  pre_sigs : pre₁.sigs = Sigs.Prefix.trans pre₀.sigs ext.sigs
  coord_mono : ∀ n rc₀, ρ₀.coord n = some rc₀ → ρ₁.coord n = some (rc₀.map ext.sigs)
  indDecor_mono : ∀ {ι : IndSig} (η : Head ζ₀ (.inductive ι)) (d : IndBlockDecor E₀ η),
    ρ₀.indDecor η = some d → ρ₁.indDecor (η.map ext.sigs) = some (d.map ext)

section Map

variable {ζ₀ ζ₁ : Sigs} {E₀ : Env ζ₀} {E₁ : Env ζ₁}
  {pre₀ : punitEnv.as ⟶ E₀.as} {pre₁ : punitEnv.as ⟶ E₁.as}
  {ρ₀ : Roles E₀ pre₀} {ρ₁ : Roles E₁ pre₁} {ext : E₀.as ⟶ E₁.as}

theorem Roles.denote_map (hext : Roles.Extends ρ₀ ρ₁ ext)
    {ℓ : Nat} {rc : RoleCoord (ζ := ζ₀)} {us : List (Level ℓ)} {t : Expr ζ₀ ℓ 0}
    (hden : ρ₀.denote rc us = some t) :
    ρ₁.denote (rc.map ext.sigs) us = some (t.map ext.sigs) := by
  cases rc with
  | const ck nl η =>
    simp only [Roles.denote, RoleCoord.map, Option.map_eq_some_iff] at hden ⊢
    obtain ⟨ls, hls, rfl⟩ := hden
    exact ⟨ls, hls, rfl⟩
  | ind η s =>
    simp only [Roles.denote, RoleCoord.map, Option.map_eq_some_iff] at hden ⊢
    obtain ⟨ls, hls, rfl⟩ := hden
    refine ⟨ls, hls, ?_⟩
    rw [← HeadSpec.term_map, indHeadSpec_map ext]
  | ctor η s c =>
    simp only [Roles.denote, RoleCoord.map, Bind.bind, Option.bind_eq_some_iff, pure,
      Option.some.injEq] at hden ⊢
    obtain ⟨d, hd, ls, hls, rfl⟩ := hden
    refine ⟨d.map ext, hext.indDecor_mono η d hd, ls, hls, ?_⟩
    rw [← HeadSpec.term_map, ctorHeadSpec_map ext, Ctx.map_instL]
    rfl
  | @recr ι η s =>
    simp only [Roles.denote, RoleCoord.map, Bind.bind, Option.bind_eq_some_iff] at hden ⊢
    obtain ⟨d, hd, hrest⟩ := hden
    refine ⟨d.map ext, hext.indDecor_mono η d hd, ?_⟩
    change (if d.onlyProp then _ else _) = _ at hrest ⊢
    split at hrest
    · rename_i hop
      simp only [hop, ↓reduceIte, Option.bind_eq_some_iff, pure, Option.some.injEq] at hrest ⊢
      obtain ⟨ls, hls, rfl⟩ := hrest
      refine ⟨ls, hls, ?_⟩
      rw [← HeadSpec.term_map, recrHeadSpecWithPerm_map ext]
    · rename_i hop
      have hfalse : d.onlyProp = false := by cases h : d.onlyProp <;> simp_all
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte] at hrest ⊢
      cases us with
      | nil => cases hrest
      | cons l rest =>
        cases hls : listToFinFun rest ι.nlevels with
        | none => simp [hls] at hrest
        | some ls =>
          simp only [hls, Option.bind_some, pure, Option.some.injEq] at hrest ⊢
          rw [← hrest, ← HeadSpec.term_map, recrHeadSpecWithPerm_map ext]
  | quotTy η =>
    simp only [Roles.denote, RoleCoord.map, Option.map_eq_some_iff] at hden ⊢
    obtain ⟨H, hH, rfl⟩ := hden
    exact ⟨H.map ext.sigs, quotHeadSpec_map ext η .type us hH, HeadSpec.term_map _ _⟩
  | quotMk η =>
    simp only [Roles.denote, RoleCoord.map, Option.map_eq_some_iff] at hden ⊢
    obtain ⟨H, hH, rfl⟩ := hden
    exact ⟨H.map ext.sigs, quotHeadSpec_map ext η .mk us hH, HeadSpec.term_map _ _⟩
  | quotLift η =>
    simp only [Roles.denote, RoleCoord.map, Option.map_eq_some_iff] at hden ⊢
    obtain ⟨H, hH, rfl⟩ := hden
    exact ⟨H.map ext.sigs, quotHeadSpec_map ext η .lift us hH, HeadSpec.term_map _ _⟩
  | quotInd η =>
    simp only [Roles.denote, RoleCoord.map, Option.map_eq_some_iff] at hden ⊢
    obtain ⟨H, hH, rfl⟩ := hden
    exact ⟨H.map ext.sigs, quotHeadSpec_map ext η .ind us hH, HeadSpec.term_map _ _⟩

theorem Roles.head_map (hext : Roles.Extends ρ₀ ρ₁ ext)
    {ℓ : Nat} {n : Name} {us : List (Level ℓ)} {t : Expr ζ₀ ℓ 0}
    (h : ρ₀.head n us = some t) :
    ρ₁.head n us = some (t.map ext.sigs) := by
  simp only [Roles.head, Bind.bind, Option.bind_eq_some_iff] at h ⊢
  obtain ⟨rc, hrc, hden⟩ := h
  exact ⟨rc.map ext.sigs, hext.coord_mono n rc hrc, Roles.denote_map hext hden⟩

theorem Roles.litN_map (hext : Roles.Extends ρ₀ ρ₁ ext) {ℓ : Nat} :
    ∀ (k : Nat) {t : Expr ζ₀ ℓ 0},
      ρ₀.litN k = some t → ρ₁.litN k = some (t.map ext.sigs)
  | 0, _, h => Roles.head_map hext h
  | k + 1, _, h => by
    simp only [Roles.litN, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h ⊢
    obtain ⟨s, hs, n, hn, rfl⟩ := h
    exact ⟨s.map ext.sigs, Roles.head_map hext hs, n.map ext.sigs, Roles.litN_map hext k hn, rfl⟩

theorem Roles.litL_map (hext : Roles.Extends ρ₀ ρ₁ ext) {ℓ : Nat} :
    ∀ (cs : List Char) {t : Expr ζ₀ ℓ 0},
      ρ₀.litL cs = some t → ρ₁.litL cs = some (t.map ext.sigs)
  | [], _, h => by
    simp only [Roles.litL, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h ⊢
    obtain ⟨nil_, hnil, ch, hch, rfl⟩ := h
    exact ⟨nil_.map ext.sigs, Roles.head_map hext hnil, ch.map ext.sigs, Roles.head_map hext hch, rfl⟩
  | c :: cs, _, h => by
    simp only [Roles.litL, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h ⊢
    obtain ⟨cons_, hcons, ch, hch, ofN, hofN, n, hn, tl, htl, rfl⟩ := h
    exact ⟨cons_.map ext.sigs, Roles.head_map hext hcons, ch.map ext.sigs, Roles.head_map hext hch,
      ofN.map ext.sigs, Roles.head_map hext hofN, n.map ext.sigs, Roles.litN_map hext c.toNat hn,
      tl.map ext.sigs, Roles.litL_map hext cs htl, rfl⟩

theorem Roles.litS_map (hext : Roles.Extends ρ₀ ρ₁ ext) {ℓ : Nat} {s : String} {t : Expr ζ₀ ℓ 0}
    (h : ρ₀.litS s = some t) :
    ρ₁.litS s = some (t.map ext.sigs) := by
  simp only [Roles.litS, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h ⊢
  obtain ⟨ofL, hofL, l, hl, rfl⟩ := h
  exact ⟨ofL.map ext.sigs, Roles.head_map hext hofL, l.map ext.sigs, Roles.litL_map hext s.toList hl, rfl⟩

theorem Reads.map (hext : Roles.Extends ρ₀ ρ₁ ext)
    {ps : List Name} {hnd : ps.Nodup} {n m : Nat}
    {Ξ : LocalContext ζ₀ ps.length n m} {φ : Nat → Option (Var n)}
    {t : Term} {e : Expr ζ₀ ps.length n}
    (h : Reads E₀ .all ρ₀ ps hnd Ξ φ t e) :
    Reads E₁ .all ρ₁ ps hnd (localTeleMap ext.sigs Ξ) φ t (e.map ext.sigs) := by
  induction h with
  | bound hlt => exact .bound hlt
  | free hfv => exact .free hfv
  | sort hu => exact .sort hu
  | const hls hhd =>
    rw [Expr.map_wkClosed]
    exact .const hls (Roles.head_map hext hhd)
  | app _ _ ihf iha => exact .app ihf iha
  | lam _ _ ihd ihb => exact .lam ihd ihb
  | pi _ _ ihd ihb => exact .pi ihd ihb
  | letE _ _ _ iht ihv ihb => exact .letE iht ihv ihb
  | natLit hlit =>
    rw [Expr.map_wkClosed]
    exact .natLit (Roles.litN_map hext _ hlit)
  | strLit hlit =>
    rw [Expr.map_wkClosed]
    exact .strLit (Roles.litS_map hext hlit)
  | @proj ι η n m Ξ φ owner idx s s' sSort c hi ls v ps_raw fieldIdx dec
      hco hdec huniq hlt hfi _ hsty _ hgp ihs =>
    rw [canonicalProjTerm_map ext, head_map_trans, ← hext.pre_sigs]
    have hsty' := hsty.map (K₂ := .all) ext (fun _ _ _ => trivial)
    rw [← localTeleMap_toCtx ext.sigs Ξ] at hsty'
    have hsubEq : (s'.subst Ξ.letSubst).map ext.sigs =
        (s'.map ext.sigs).subst (localTeleMap ext.sigs Ξ).letSubst := by
      rw [Expr.map_subst, localTeleMap_letSubst]; rfl
    have hpsEq : (Expr.ind η sSort ls (fun p => (ps_raw p).subst Ξ.letSubst) hi.elim).map ext.sigs =
        .ind (η.map ext.sigs) sSort ls
          (fun p => ((ps_raw p).map ext.sigs).subst (localTeleMap ext.sigs Ξ).letSubst) hi.elim := by
      change Expr.ind (η.map ext.sigs) sSort ls
          (fun p => ((ps_raw p).subst Ξ.letSubst).map ext.sigs)
          (fun i => (hi.elim i : Expr ζ₀ ps.length m).map ext.sigs) =
        .ind (η.map ext.sigs) sSort ls
          (fun p => ((ps_raw p).map ext.sigs).subst (localTeleMap ext.sigs Ξ).letSubst) hi.elim
      congr 1
      · funext p; rw [Expr.map_subst, localTeleMap_letSubst]; rfl
      · funext i; exact hi.elim i
    rw [hsubEq, hpsEq] at hsty'
    have hgp' := hgp.1.map ext
    rw [head_map_trans, ← hext.pre_sigs] at hgp'
    exact .proj (hext.coord_mono _ _ hco) (hext.indDecor_mono η dec hdec) huniq hlt hfi ihs hsty'
      (fun _ => trivial) ⟨hgp', propProjTelescopeOK_map ext hext.pre_sigs hgp.2⟩

theorem ProjTeleOK.map (hext : Roles.Extends ρ₀ ρ₁ ext)
    {ℓ n : Nat} {t : Term} {e : Expr ζ₀ ℓ n}
    (h : ProjTeleOK E₀ ρ₀ t e) :
    ProjTeleOK E₁ ρ₁ t (e.map ext.sigs) := by
  induction h with
  | bound => exact .bound
  | free => exact .free
  | sort => exact .sort
  | const => exact .const
  | natLit => exact .natLit
  | strLit => exact .strLit
  | app _ _ ihf iha => exact .app ihf iha
  | lam _ _ ihd ihb => exact .lam ihd ihb
  | pi _ _ ihd ihb => exact .pi ihd ihb
  | letE _ _ _ iht ihv ihb => exact .letE iht ihv ihb
  | @proj ι η ℓ n owner idx s s' sSort c hi ls v ps_raw fieldIdx dec
      hco hdec huniq hlt hfi _ hok ihs =>
    rw [canonicalProjTerm_map ext, head_map_trans, ← hext.pre_sigs]
    exact .proj (hext.coord_mono _ _ hco) (hext.indDecor_mono η dec hdec) huniq hlt hfi ihs
      (propProjTelescopeOK_map ext hext.pre_sigs hok)

end Map

/-! ### Uniqueness of readings on projection-free trees -/

/-- A term tree containing no `.proj` constructor. -/
def Term.NoProj : Term → Prop
  | .bound _ | .free _ | .sort _ | .const _ _ | .natLit _ | .strLit _ => True
  | .app f a => f.NoProj ∧ a.NoProj
  | .lam d b | .pi d b => d.NoProj ∧ b.NoProj
  | .letE ty v b => ty.NoProj ∧ v.NoProj ∧ b.NoProj
  | .proj _ _ _ => False

theorem Reads.det_noProj {ζ : Sigs} {E : Env ζ} {R : HeadRuleSet ζ} {pre : punitEnv.as ⟶ E.as}
    {ρ : Roles E pre} {ps : List Name} {hnd : ps.Nodup} {t : Term} (hnp : t.NoProj) :
    ∀ {n m : Nat} {Ξ : LocalContext ζ ps.length n m} {φ : Nat → Option (Var n)}
      {e₁ e₂ : Expr ζ ps.length n},
      Reads E R ρ ps hnd Ξ φ t e₁ → Reads E R ρ ps hnd Ξ φ t e₂ → e₁ = e₂ := by
  induction t with
  | bound i =>
    intro _ _ _ _ _ _ h₁ h₂; cases h₁; cases h₂; rfl
  | free i =>
    intro _ _ _ _ _ _ h₁ h₂
    cases h₁ with | free hf₁ =>
    cases h₂ with | free hf₂ => rw [hf₁] at hf₂; cases hf₂; rfl
  | sort l =>
    intro _ _ _ _ _ _ h₁ h₂
    cases h₁ with | sort hu₁ =>
    cases h₂ with | sort hu₂ => rw [ULevel.Denotes.det hnd hu₁ hu₂]
  | const c us =>
    intro _ _ _ _ _ _ h₁ h₂
    cases h₁ with | const hls₁ hhd₁ =>
    cases h₂ with | const hls₂ hhd₂ =>
      rw [ULevel.Denotes.list_det hnd hls₁ hls₂] at hhd₁
      rw [hhd₁] at hhd₂; cases hhd₂; rfl
  | app f a ihf iha =>
    intro _ _ _ _ _ _ h₁ h₂
    cases h₁ with | app hf₁ ha₁ =>
    cases h₂ with | app hf₂ ha₂ =>
      rw [ihf hnp.1 hf₁ hf₂, iha hnp.2 ha₁ ha₂]
  | lam d b ihd ihb =>
    intro _ _ _ _ _ _ h₁ h₂
    cases h₁ with | lam hd₁ hb₁ =>
    cases h₂ with | lam hd₂ hb₂ =>
      have hd := ihd hnp.1 hd₁ hd₂
      subst hd
      rw [ihb hnp.2 hb₁ hb₂]
  | pi d b ihd ihb =>
    intro _ _ _ _ _ _ h₁ h₂
    cases h₁ with | pi hd₁ hb₁ =>
    cases h₂ with | pi hd₂ hb₂ =>
      have hd := ihd hnp.1 hd₁ hd₂
      subst hd
      rw [ihb hnp.2 hb₁ hb₂]
  | letE ty v b iht ihv ihb =>
    intro _ _ _ _ _ _ h₁ h₂
    cases h₁ with | letE ht₁ hv₁ hb₁ =>
    cases h₂ with | letE ht₂ hv₂ hb₂ =>
      have ht := iht hnp.1 ht₁ ht₂
      have hv := ihv hnp.2.1 hv₁ hv₂
      subst ht; subst hv
      rw [ihb hnp.2.2 hb₁ hb₂]
  | natLit k =>
    intro _ _ _ _ _ _ h₁ h₂
    cases h₁ with | natLit hl₁ =>
    cases h₂ with | natLit hl₂ => rw [hl₁] at hl₂; cases hl₂; rfl
  | strLit s =>
    intro _ _ _ _ _ _ h₁ h₂
    cases h₁ with | strLit hl₁ =>
    cases h₂ with | strLit hl₂ => rw [hl₁] at hl₂; cases hl₂; rfl
  | proj _ _ _ => exact hnp.elim

theorem TypedReads.of_noProj {ζ : Sigs} {E : Env ζ} {R : HeadRuleSet ζ} {pre : punitEnv.as ⟶ E.as}
    {ρ : Roles E pre} {ps : List Name} {hnd : ps.Nodup} {t : Term} (hnp : t.NoProj)
    {r T : Expr ζ ps.length 0}
    (hr : Reads E R ρ ps hnd .nil (fun _ => none) t r)
    (hty : E[.nil] ⊢[R] r : T) :
    TypedReads E R ρ ps hnd .nil (fun _ => none) t r T := by
  have hσ : (LocalContext.nil : LocalContext ζ ps.length 0 0).letSubst = Subst.id :=
    funext fun v => v.elim0
  refine ⟨hr, by simpa [LocalContext.toCtx, hσ] using hty, fun r' hr' => ?_⟩
  rw [← Reads.det_noProj hnp hr hr']
  simpa [LocalContext.toCtx, hσ] using hty

/-! ### Oriented recursor rule RHS syntax -/

/-- Peel the first `n` leading `.lam` binders of a tree. -/
def peelLams : Nat → Term → Option (List Term × Term)
  | 0, e => some (List.nil, e)
  | n + 1, .lam d b => (peelLams n b).map fun (doms, body) => (d :: doms, body)
  | _ + 1, _ => none

/-- Decompose a nested `.app` tree into its head and argument list. -/
def Term.appSpine : Term → Term × List Term
  | .app f a => let (hd, args) := Term.appSpine f; (hd, args ++ [a])
  | t => (t, List.nil)

/-- Global 0-based minor index of constructor `(idx, c)` across primary then auxiliary sorts. -/
def globalMinorIdx {ι : IndSig} (idx : ι.SortIdx) (c : Fin (ι.allNctors idx)) : Nat :=
  match idx with
  | .inl s => (Fin.encodeSigma ι.nctors ⟨s, c⟩).val
  | .inr a => Fin.sum ι.nctors + (Fin.encodeSigma ι.auxNctors ⟨a, c⟩).val

/-- Pre-conversion oriented recursor rule RHS on `Term` trees (`kernel-end-statement-leap.md` §1.10).
Defeats a self-redex rule (`λ P M m => T.rec P M m T.mk`) directly on syntax. -/
def OrientedRuleRhs {ζ : Sigs} {E : Env ζ} (coord : Name → Option (RoleCoord (ζ := ζ)))
    {ι : IndSig} (η : Head ζ (.inductive ι)) (decor : IndBlockDecor E η)
    (psRec : List Name) (idx : ι.SortIdx) (c : Fin (ι.allNctors idx)) (rhs : Term) : Prop :=
  let nMotives := ι.nsorts + ι.nnested
  let nMinors := Fin.sum ι.nctors + Fin.sum ι.auxNctors
  let arity := ι.allCtorArity idx c
  let nIhs := ι.allCtorNIhs idx c
  let nBinders := ι.nparams + nMotives + nMinors + arity
  let minorDeBruijn := arity + (nMinors - 1 - globalMinorIdx idx c)
  ∃ outerDoms body,
    peelLams nBinders rhs = some (outerDoms, body) ∧
    let (hd, args) := Term.appSpine body
    hd = .bound minorDeBruijn ∧
    args.length = arity + nIhs ∧
    (∀ k : Fin arity, args[k.val]? = some (.bound (arity - 1 - k.val))) ∧
    (∀ q : Fin nIhs,
      let coreIdx := publicIhCoreIdx decor idx c q
      let ihArity := ι.allCtorIhArity idx c coreIdx
      let target := ι.allCtorIhTarget idx c coreIdx
      let pubFieldIdx := ((decor.ctorPerm idx c).toLean (ι.allCtorIhFieldPos idx c coreIdx)).val
      ∃ ihNode ihDoms ihBody recName,
        args[arity + q.val]? = some ihNode ∧
        peelLams ihArity ihNode = some (ihDoms, ihBody) ∧
        coord recName = some (.recr η target) ∧
        let (rHd, rArgs) := Term.appSpine ihBody
        rHd = .const recName (psRec.map .param) ∧
        rArgs.length = ι.nparams + nMotives + nMinors + ι.allNindices target + 1 ∧
        (∀ b : Fin (ι.nparams + nMotives + nMinors),
          rArgs[b.val]? =
            some (.bound (ihArity + arity + (ι.nparams + nMotives + nMinors - 1 - b.val)))) ∧
        ∃ majNode,
          rArgs[ι.nparams + nMotives + nMinors + ι.allNindices target]? = some majNode ∧
          Term.appSpine majNode =
            (.bound (ihArity + (arity - 1 - pubFieldIdx)),
             (List.finRange ihArity).map fun x => .bound (ihArity - 1 - x.val)))

end Model
