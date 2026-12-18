module

public import Model.Pred

/-!
# Queries and their postconditions

`Query`, `QueryAnswer`, `peelBinders`, `peelPis`, `peelLams`, `PeelTeleReads`,
`LocalTeleWF`, `ReturnedDomainsMatch`, and `Answers`.
-/

@[expose] public section

namespace Model

open Metalean Metalean.Checker.Value CategoryTheory Leap.EndStatement

inductive Query where
  | whnf (params : List Name) (e : Term) (n : Nat)
  | infer (params : List Name) (e : Term) (n : Nat)
  | defEq (params : List Name) (a b : Term) (n : Nat)
  deriving DecidableEq, Repr

def Query.params : Query → List Name
  | .whnf ps _ _ => ps
  | .infer ps _ _ => ps
  | .defEq ps _ _ _ => ps

def Query.n : Query → Nat
  | .whnf _ _ n => n
  | .infer _ _ n => n
  | .defEq _ _ _ n => n

def Query.arg1 : Query → Term
  | .whnf _ e _ => e
  | .infer _ e _ => e
  | .defEq _ a _ _ => a

inductive QueryAnswer where
  | term (t : Term)
  | flag (eq : Bool)
  deriving DecidableEq, Repr

/-- Peel the first `n` leading `.lam`/`.letE` binders of a tree. -/
def peelBinders : Nat → Term → Option (List (Term ⊕ (Term × Term)) × Term)
  | 0, e => some (List.nil, e)
  | n + 1, .lam d b => (peelBinders n b).map fun (bs, body) => (.inl d :: bs, body)
  | n + 1, .letE ty v b => (peelBinders n b).map fun (bs, body) => (.inr (ty, v) :: bs, body)
  | _ + 1, _ => none

/-- Peel the first `n` leading `.pi` binders of a tree. -/
def peelPis : Nat → Term → Option (List Term × Term)
  | 0, e => some (List.nil, e)
  | n + 1, .pi d b => (peelPis n b).map fun (doms, body) => (d :: doms, body)
  | _ + 1, _ => none

/-- Reading of peeled written λ/let binders into a `LocalTele`. -/
inductive PeelTeleReads (P : Pred) (ps : List Name) (hnd : ps.Nodup) :
    List (Term ⊕ (Term × Term)) → {n m : Nat} → LocalContext P.ζ ps.length n m → Prop where
  | nil : PeelTeleReads P ps hnd List.nil .nil
  | snocVar {bs n m} {Ξ : LocalContext P.ζ ps.length n m} {t A} :
      PeelTeleReads P ps hnd bs Ξ →
      Reads P.E .all P.ρ ps hnd Ξ (fun _ => none) t A →
      PeelTeleReads P ps hnd (bs ++ ([.inl t])) (Ξ.snocVar A)
  | snocLet {bs n m} {Ξ : LocalContext P.ζ ps.length n m} {t v A V} :
      PeelTeleReads P ps hnd bs Ξ →
      Reads P.E .all P.ρ ps hnd Ξ (fun _ => none) t A →
      Reads P.E .all P.ρ ps hnd Ξ (fun _ => none) v V →
      PeelTeleReads P ps hnd (bs ++ ([.inr (t, v)])) (Ξ.snocLet A V)

/-- Well-formedness of a let-bearing local telescope: at each prefix, `A[σ]` is a type and (for
`snocLet`) `v[σ] : A[σ]`. -/
inductive LocalTeleWF {ζ : Sigs} (E : Env ζ) {ℓ : Nat} :
    {n m : Nat} → LocalContext ζ ℓ n m → Prop where
  | nil : LocalTeleWF E .nil
  | snocVar {n m} {Ξ : LocalContext ζ ℓ n m} {A : Expr ζ ℓ n} :
      LocalTeleWF E Ξ →
      (E[Ξ.toCtx] ⊢ A.subst Ξ.letSubst typ) →
      LocalTeleWF E (Ξ.snocVar A)
  | snocLet {n m} {Ξ : LocalContext ζ ℓ n m} {A v : Expr ζ ℓ n} :
      LocalTeleWF E Ξ →
      (E[Ξ.toCtx] ⊢ A.subst Ξ.letSubst typ) →
      (E[Ξ.toCtx] ⊢ v.subst Ξ.letSubst : A.subst Ξ.letSubst) →
      LocalTeleWF E (Ξ.snocLet A v)

/-- Each returned domain reads coherently and converts to the corresponding binder domain of `Ξ`. -/
inductive ReturnedDomainsMatch (P : Pred) (ps : List Name) (hnd : ps.Nodup) :
    {n m : Nat} → LocalContext P.ζ ps.length n m → List Term → Prop where
  | nil : ReturnedDomainsMatch P ps hnd .nil List.nil
  | snocVar {n m} {Ξ : LocalContext P.ζ ps.length n m} {A : Expr P.ζ ps.length n}
      {doms : List Term} {d : Term} {D : Expr P.ζ ps.length n} {u : Level ps.length} :
      ReturnedDomainsMatch P ps hnd Ξ doms →
      TypedReads P.E .all P.ρ ps hnd Ξ (fun _ => none) d D (.sort u) →
      (P.E[Ξ.toCtx] ⊢ D.subst Ξ.letSubst ≡ A.subst Ξ.letSubst : .sort u) →
      ReturnedDomainsMatch P ps hnd (Ξ.snocVar A) (doms ++ ([d]))
  | snocLet {n m} {Ξ : LocalContext P.ζ ps.length n m} {A v : Expr P.ζ ps.length n}
      {doms : List Term} {d : Term} {D : Expr P.ζ ps.length n} {u : Level ps.length} :
      ReturnedDomainsMatch P ps hnd Ξ doms →
      TypedReads P.E .all P.ρ ps hnd Ξ (fun _ => none) d D (.sort u) →
      (P.E[Ξ.toCtx] ⊢ D.subst Ξ.letSubst ≡ A.subst Ξ.letSubst : .sort u) →
      ReturnedDomainsMatch P ps hnd (Ξ.snocLet A v) (doms ++ ([d]))

/-- What a successful query `(q, ans)` establishes after entries `es`: in every well-formed
environment `P` denoted by `logical es`, under any well-formed reading `Ξ` of the first `n`
binders, the answer is a derivable `Metalean` judgment. -/
def Answers (es : List Entry) (q : Query) (ans : QueryAnswer) : Prop :=
  ∀ (P : Pred), P.rows = logical es →
    let ps := q.params; let n := q.n
    ∃ hnd : ps.Nodup,
      ∀ bs₁ body₁, peelBinders n q.arg1 = some (bs₁, body₁) →
      ∀ m (Ξ : LocalContext P.ζ ps.length n m),
        PeelTeleReads P ps hnd bs₁ Ξ → LocalTeleWF P.E Ξ →
        match q, ans with
        | .infer _ _ _, .term res =>
            ∃ (piDoms : List Term) (resBody : Term) (e T : Expr P.ζ ps.length n) (uT : Level ps.length),
              peelPis n res = some (piDoms, resBody) ∧
              ReturnedDomainsMatch P ps hnd Ξ piDoms ∧
              TypedReads P.E .all P.ρ ps hnd Ξ (fun _ => none) resBody T (.sort uT) ∧
              TypedReads P.E .all P.ρ ps hnd Ξ (fun _ => none) body₁ e (T.subst Ξ.letSubst) ∧
              (P.E[Ξ.toCtx] ⊢ T.subst Ξ.letSubst : .sort uT) ∧
              (P.E[Ξ.toCtx] ⊢ e.subst Ξ.letSubst : T.subst Ξ.letSubst)
        | .whnf _ _ _, .term res =>
            ∀ (e : Expr P.ζ ps.length n) (T : Expr P.ζ ps.length m),
              Reads P.E .all P.ρ ps hnd Ξ (fun _ => none) body₁ e →
              (P.E[Ξ.toCtx] ⊢ e.subst Ξ.letSubst : T) →
              ∃ (lamDoms : List Term) (resBody : Term) (w : Expr P.ζ ps.length n),
                peelLams n res = some (lamDoms, resBody) ∧
                ReturnedDomainsMatch P ps hnd Ξ lamDoms ∧
                TypedReads P.E .all P.ρ ps hnd Ξ (fun _ => none) resBody w T ∧
                (P.E[Ξ.toCtx] ⊢ e.subst Ξ.letSubst ≡ w.subst Ξ.letSubst : T)
        | .defEq _ _ b _, .flag true =>
            ∀ bs₂ body₂, peelBinders n b = some (bs₂, body₂) →
            ∀ (e₁ e₂ : Expr P.ζ ps.length n) (T : Expr P.ζ ps.length m),
              Reads P.E .all P.ρ ps hnd Ξ (fun _ => none) body₁ e₁ →
              Reads P.E .all P.ρ ps hnd Ξ (fun _ => none) body₂ e₂ →
              (P.E[Ξ.toCtx] ⊢ e₁.subst Ξ.letSubst : T) →
              (P.E[Ξ.toCtx] ⊢ e₂.subst Ξ.letSubst : T) →
              (P.E[Ξ.toCtx] ⊢ e₁.subst Ξ.letSubst ≡ e₂.subst Ξ.letSubst : T)
        | .defEq _ _ _ _, .flag false => True
        | _, _ => False

end Model
