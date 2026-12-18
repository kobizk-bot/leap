module

public import Model.Reads

/-!
# End-statement `Roles`, `Reads`, and `TypedReads` (milestone 5.0, `kernel-end-statement-leap.md` §1.7)

Statement-level `Roles E` (bundling the seed prefix `Env.Prefix punitEnv E`), `Reads`, and
`TypedReads` over `Model` trees (`Name`, `ULevel`, `Term`), and `EnvExtends`. Their facts are in
`LeapRefinement.Statement.ReadsFacts`.
-/

@[expose] public section

namespace Leap.Statement

open Metalean Metalean.Checker.Value CategoryTheory Leap.EndStatement
open Model (Name ULevel Term)

/-! ### `Roles`, `Reads`, and `TypedReads` (§1.7) -/

/-- Maps surface declaration names to entries of the Metalean environment `E`, with inductive metadata (`indDecor`) and a private `PUnit` seed.
Which component of `E` each declared name is. `E` starts with one private entry, the seed
`punitEnv`, which the reading of projections uses; no name has a role in it. -/
structure Roles {ζ : Sigs} (E : Env ζ) where
  basePrefix : Env.Prefix punitEnv E
  coord : Name → Option (RoleCoord (ζ := ζ))
  indDecor : ∀ {ι} (η : Head ζ (.inductive ι)), Option (IndBlockDecor E η)
  coordInj : ∀ n₁ n₂ rc, coord n₁ = some rc → coord n₂ = some rc → n₁ = n₂
  disjointFromBase : ∀ n rc, coord n = some rc →
    rc.entryIndex ≠ ((Head.here : Head punitSigs (.inductive PUnit.sig)).map basePrefix.sigs).position

/-- The seed's `PUnit`, as a head of `E`. -/
def Roles.baseEnvHead {ζ : Sigs} {E : Env ζ} (ρ : Roles E) : Head ζ (.inductive PUnit.sig) :=
  Head.here.map ρ.basePrefix.sigs

/-- The closed term of a role at universe levels `us`; `none` when the number of levels is wrong.
A recursor that eliminates into every sort takes the motive's level first. -/
noncomputable def Roles.denote {ζ : Sigs} {E : Env ζ} (ρ : Roles E) {ℓ : Nat} :
    RoleCoord (ζ := ζ) → List (Level ℓ) → Option (Expr ζ ℓ 0)
  | .const _ nl η, us => (listToFinFun us nl).map (.const η)
  | .ind (ι := ι) η s, us => (listToFinFun us ι.nlevels).map fun ls => (indHeadSpec E η s ls).term
  | .ctor (ι := ι) η s c, us => do
      let d ← ρ.indDecor η
      let ls ← listToFinFun us ι.nlevels
      pure (ctorHeadSpec E η s c ls (d.ctorPerm (.inl s) c) (d.srcFields (.inl s) c){ls}).term
  | .recr (ι := ι) η s, us => do
      let d ← ρ.indDecor η
      if d.onlyProp then
        let ls ← listToFinFun us ι.nlevels
        pure (recrHeadSpecWithPerm E η s ls .zero d).term
      else match us with
        | l :: rest => do
            let ls ← listToFinFun rest ι.nlevels
            pure (recrHeadSpecWithPerm E η s ls l d).term
        | [] => none
  | .quotTy η, us => (quotHeadSpec E η .type us).map HeadSpec.term
  | .quotMk η, us => (quotHeadSpec E η .mk us).map HeadSpec.term
  | .quotLift η, us => (quotHeadSpec E η .lift us).map HeadSpec.term
  | .quotInd η, us => (quotHeadSpec E η .ind us).map HeadSpec.term

/-- The term of the name `n` at levels `us`. -/
noncomputable def Roles.head {ζ : Sigs} {E : Env ζ} (ρ : Roles E) {ℓ : Nat}
    (n : Name) (us : List (Level ℓ)) : Option (Expr ζ ℓ 0) :=
  ρ.coord n >>= fun rc => ρ.denote rc us

/-- A numeric literal is the unary numeral of the declared `Nat`. -/
noncomputable def Roles.litN {ζ : Sigs} {E : Env ζ} (ρ : Roles E) {ℓ : Nat} :
    Nat → Option (Expr ζ ℓ 0)
  | 0 => ρ.head `Nat.zero List.nil
  | k + 1 => do
      let s ← ρ.head `Nat.succ List.nil
      let n ← ρ.litN k
      pure (.app s n)

/-- A list of characters, as a term of the declared `List Char`. -/
noncomputable def Roles.litL {ζ : Sigs} {E : Env ζ} (ρ : Roles E) {ℓ : Nat} :
    List Char → Option (Expr ζ ℓ 0)
  | [] => do
      let nil ← ρ.head `List.nil ([.zero])
      let ch ← ρ.head `Char List.nil
      pure (.app nil ch)
  | c :: cs => do
      let cons ← ρ.head `List.cons ([.zero])
      let ch ← ρ.head `Char List.nil
      let ofNat ← ρ.head `Char.ofNat List.nil
      let n ← ρ.litN c.toNat
      let tl ← ρ.litL cs
      pure (.app (.app (.app cons ch) (.app ofNat n)) tl)

/-- A string literal is `String.ofList` of its characters. -/
noncomputable def Roles.litS {ζ : Sigs} {E : Env ζ} (ρ : Roles E) {ℓ : Nat}
    (s : String) : Option (Expr ζ ℓ 0) := do
  let ofL ← ρ.head `String.ofList List.nil
  let l ← ρ.litL s.toList
  pure (.app ofL l)

/-- A level tree over the universe parameters `ps` is the level `u`. -/
inductive ULevel.Denotes (ps : List Name) : ULevel → Level ps.length → Prop where
  | zero : ULevel.Denotes ps .zero .zero
  | succ {l u} : ULevel.Denotes ps l u → ULevel.Denotes ps (.succ l) (.succ u)
  | max {a b u v} : ULevel.Denotes ps a u → ULevel.Denotes ps b v →
      ULevel.Denotes ps (.max a b) (.max u v)
  | imax {a b u v} : ULevel.Denotes ps a u → ULevel.Denotes ps b v →
      ULevel.Denotes ps (.imax a b) (.imax u v)
  | param (i : Fin ps.length) : ULevel.Denotes ps (.param ps[i]) (.param i)

/-- The tree `t` is the term `e` of `E`, under universe parameters `ps` and the local context `Ξ`.
A tree with a free-variable node has no reading. -/
inductive Reads {ζ : Sigs} (E : Env ζ) (ρ : Roles E) (ps : List Name) :
    {n m : Nat} → LocalContext ζ ps.length n m → Term → Expr ζ ps.length n → Prop where
  | bound {n m} {Ξ : LocalContext ζ ps.length n m} {i : Nat} (h : i < n) :
      Reads E ρ ps Ξ (.bound i) (.var ⟨n - 1 - i, by omega⟩)
  | sort {n m} {Ξ : LocalContext ζ ps.length n m} {l : ULevel} {u : Level ps.length} :
      ULevel.Denotes ps l u → Reads E ρ ps Ξ (.sort l) (.sort u)
  | const {n m} {Ξ : LocalContext ζ ps.length n m} {c : Name} {us : List ULevel}
      {ls : List (Level ps.length)} {t : Expr ζ ps.length 0} :
      List.Forall₂ (ULevel.Denotes ps) us ls → ρ.head c ls = some t →
      Reads E ρ ps Ξ (.const c us) t.wkClosed
  | app {n m} {Ξ : LocalContext ζ ps.length n m} {f a : Term} {f' a' : Expr ζ ps.length n} :
      Reads E ρ ps Ξ f f' → Reads E ρ ps Ξ a a' → Reads E ρ ps Ξ (.app f a) (.app f' a')
  | lam {n m} {Ξ : LocalContext ζ ps.length n m} {d b : Term}
      {d' : Expr ζ ps.length n} {b' : Expr ζ ps.length (n + 1)} :
      Reads E ρ ps Ξ d d' → Reads E ρ ps (Ξ.snocVar d') b b' →
      Reads E ρ ps Ξ (.lam d b) (.lam d' b')
  | pi {n m} {Ξ : LocalContext ζ ps.length n m} {d b : Term}
      {d' : Expr ζ ps.length n} {b' : Expr ζ ps.length (n + 1)} :
      Reads E ρ ps Ξ d d' → Reads E ρ ps (Ξ.snocVar d') b b' →
      Reads E ρ ps Ξ (.pi d b) (.forallE d' b')
  | letE {n m} {Ξ : LocalContext ζ ps.length n m} {ty v b : Term}
      {ty' v' : Expr ζ ps.length n} {b' : Expr ζ ps.length (n + 1)} :
      Reads E ρ ps Ξ ty ty' → Reads E ρ ps Ξ v v' → Reads E ρ ps (Ξ.snocLet ty' v') b b' →
      Reads E ρ ps Ξ (.letE ty v b) (.letE ty' v' b')
  | natLit {n m} {Ξ : LocalContext ζ ps.length n m} {k : Nat} {t : Expr ζ ps.length 0} :
      ρ.litN k = some t → Reads E ρ ps Ξ (.natLit k) t.wkClosed
  | strLit {n m} {Ξ : LocalContext ζ ps.length n m} {s : String} {t : Expr ζ ps.length 0} :
      ρ.litS s = some t → Reads E ρ ps Ξ (.strLit s) t.wkClosed
  | proj {n m} {ι : IndSig} {η : Head ζ (.inductive ι)} {Ξ : LocalContext ζ ps.length n m}
      {owner : Name} {idx : Nat} {s : Term} {s' : Expr ζ ps.length n}
      {sSort : Fin ι.nsorts} {c : Fin (ι.nctors sSort)} {hi : IsEmpty (Fin (ι.nindices sSort))}
      {ls : Fin ι.nlevels → Level ps.length} {v : Level ps.length}
      {psRaw : Fin ι.nparams → Expr ζ ps.length n} {d : IndBlockDecor E η}
      (hlt : idx < ι.allCtorArity (.inl sSort) c) :
      ρ.coord owner = some (.ind η sSort) → ρ.indDecor η = some d →
      (∀ c' : Fin (ι.nctors sSort), c' = c) →
      Reads E ρ ps Ξ s s' →
      (E[Ξ.toCtx] ⊢ s'.subst Ξ.letSubst :
        .ind η sSort ls (fun p => (psRaw p).subst Ξ.letSubst) hi.elim) →
      TelescopeProjOK E η ρ.baseEnvHead sSort c hi ls v
        (d.ctorPerm (.inl sSort) c) (d.srcFields (.inl sSort) c) ⟨idx, hlt⟩ →
      Reads E ρ ps Ξ (.proj owner idx s)
        (canonicalProjTerm E η ρ.baseEnvHead sSort c hi ls v psRaw
          (splitFields ((d.ctorPerm (.inl sSort) c).toMeta ⟨idx, hlt⟩)) s')

/-- `t` reads as `r`, `r` has type `T`, and every other reading of `t` is convertible to `r` at
`T`. -/
def TypedReads {ζ : Sigs} (E : Env ζ) (ρ : Roles E) (ps : List Name) {n m : Nat}
    (Ξ : LocalContext ζ ps.length n m) (t : Term) (r : Expr ζ ps.length n)
    (T : Expr ζ ps.length m) : Prop :=
  Reads E ρ ps Ξ t r ∧ (E[Ξ.toCtx] ⊢ r.subst Ξ.letSubst : T) ∧
  ∀ r', Reads E ρ ps Ξ t r' → (E[Ξ.toCtx] ⊢ r.subst Ξ.letSubst ≡ r'.subst Ξ.letSubst : T)

/-! ### Environment extension (`EnvExtends`) -/

/-- `(E₁, ρ₁)` extends `(E₀, ρ₀)` along an environment prefix preserving the seed, all existing
role coordinates, and all existing inductive decorations. -/
def EnvExtends {ζ₀ ζ₁ : Sigs} (E₀ : Env ζ₀) (ρ₀ : Roles E₀) (E₁ : Env ζ₁) (ρ₁ : Roles E₁) : Prop :=
  ∃ ext : Env.Prefix E₀ E₁,
    ρ₁.basePrefix.sigs = Sigs.Prefix.trans ρ₀.basePrefix.sigs ext.sigs ∧
    (∀ n rc₀, ρ₀.coord n = some rc₀ → ρ₁.coord n = some (rc₀.map ext.sigs)) ∧
    (∀ {ι : IndSig} (η : Head ζ₀ (.inductive ι)) (d : IndBlockDecor E₀ η),
      ρ₀.indDecor η = some d → ρ₁.indDecor (η.map ext.sigs) = some (d.map ext))

end Leap.Statement
