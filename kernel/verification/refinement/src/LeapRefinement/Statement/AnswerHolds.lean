module

public import LeapRefinement.Statement.Reading

/-!
# End-statement `QueryAnswerHolds`, `InspectAnswerHolds`, `RowMatchesEnv`, and `RecursorRuleRhs` (milestone 5.0, `kernel-end-statement-leap.md` §1.10)

Tree-level peeling helpers (`peelBinders`, `peelPis`, `peelLams`, `Term.appSpine`), local telescope
judgments (`PeelTeleReads`, `LocalContextWF`, `ReturnedDomainsMatch`), oriented recursor rule syntax
(`globalMinorIdx`, `RecursorRuleRhs`), row-inspection specification (`RowMatchesEnv`), `QueryAnswerHolds`, and `InspectAnswerHolds`.
-/

@[expose] public section

namespace Leap.Statement

open Metalean Metalean.Checker.Value Leap.EndStatement
open Model (Name ULevel Term Row Decl)

/-! ### Tree-level peeling and local-context helpers -/

/-- Peel `n` leading `lam` or `letE` binders (the local context of a query). -/
def peelBinders : Nat → Term → Option (List (Term ⊕ (Term × Term)) × Term)
  | 0, t => some ([], t)
  | n + 1, .lam d b => (peelBinders n b).map fun (bs, body) => (.inl d :: bs, body)
  | n + 1, .letE ty v b => (peelBinders n b).map fun (bs, body) => (.inr (ty, v) :: bs, body)
  | _ + 1, _ => none

/-- Peels `n` leading `pi` binders from the result of a type-inference query under `n` local binders. -/
def peelPis : Nat → Term → Option (List Term × Term)
  | 0, t => some ([], t)
  | n + 1, .pi d b => (peelPis n b).map fun (ds, body) => (d :: ds, body)
  | _ + 1, _ => none

/-- Peels `n` leading `lam` binders from the result of a weak-head-normalization query under `n` local binders. -/
abbrev peelLams := Model.peelLams

/-- Decodes `n` peeled outer `lam`/`letE` query-context binders into a Metalean local context `Ξ`.
Sequential reading of `n` peeled `lam`/`letE` binders into `Ξ : LocalContext ζ ps.length n m`. -/
inductive PeelTeleReads {ζ : Sigs} (E : Env ζ) (ρ : Roles E) (ps : List Name) :
    {n m : Nat} → List (Term ⊕ (Term × Term)) → LocalContext ζ ps.length n m → Prop where
  | nil : PeelTeleReads E ρ ps List.nil .nil
  | snocVar {n m bs} {Ξ : LocalContext ζ ps.length n m} {d d'} :
      PeelTeleReads E ρ ps bs Ξ →
      Reads E ρ ps Ξ d d' →
      PeelTeleReads E ρ ps (bs ++ [.inl d]) (Ξ.snocVar d')
  | snocLet {n m bs} {Ξ : LocalContext ζ ps.length n m} {ty ty' v v'} :
      PeelTeleReads E ρ ps bs Ξ →
      Reads E ρ ps Ξ ty ty' →
      Reads E ρ ps Ξ v v' →
      PeelTeleReads E ρ ps (bs ++ [.inr (ty, v)]) (Ξ.snocLet ty' v')

/-- Well-formedness of a Metalean local context `Ξ` in environment `E`.
Every binder of `Ξ` is well formed in `E` under `Ξ.letSubst`. -/
inductive LocalContextWF {ζ : Sigs} (E : Env ζ) {ℓ : Nat} :
    {n m : Nat} → LocalContext ζ ℓ n m → Prop where
  | nil : LocalContextWF E .nil
  | snocVar {n m} {Ξ : LocalContext ζ ℓ n m} {d u} :
      LocalContextWF E Ξ → (E[Ξ.toCtx] ⊢ d.subst Ξ.letSubst : .sort u) → LocalContextWF E (Ξ.snocVar d)
  | snocLet {n m} {Ξ : LocalContext ζ ℓ n m} {ty v u} :
      LocalContextWF E Ξ → (E[Ξ.toCtx] ⊢ ty.subst Ξ.letSubst : .sort u) →
      (E[Ξ.toCtx] ⊢ v.subst Ξ.letSubst : ty.subst Ξ.letSubst) → LocalContextWF E (Ξ.snocLet ty v)

/-- The `n` outer binder domains returned by `inferUnder`/`whnfUnder` read as types convertible to
the domains of `Ξ`. -/
inductive ReturnedDomainsMatch {ζ : Sigs} (E : Env ζ) (ρ : Roles E) (ps : List Name) :
    {n m : Nat} → LocalContext ζ ps.length n m → List Term → Prop where
  | nil : ReturnedDomainsMatch E ρ ps .nil List.nil
  | snocVar {n m} {Ξ : LocalContext ζ ps.length n m} {d doms dom D u} :
      ReturnedDomainsMatch E ρ ps Ξ doms →
      TypedReads E ρ ps Ξ dom D (.sort u) →
      (E[Ξ.toCtx] ⊢ D.subst Ξ.letSubst ≡ d.subst Ξ.letSubst : .sort u) →
      ReturnedDomainsMatch E ρ ps (Ξ.snocVar d) (doms ++ [dom])
  | snocLet {n m} {Ξ : LocalContext ζ ps.length n m} {ty v doms dom D u} :
      ReturnedDomainsMatch E ρ ps Ξ doms →
      TypedReads E ρ ps Ξ dom D (.sort u) →
      (E[Ξ.toCtx] ⊢ D.subst Ξ.letSubst ≡ ty.subst Ξ.letSubst : .sort u) →
      ReturnedDomainsMatch E ρ ps (Ξ.snocLet ty v) (doms ++ [dom])

/-! ### Oriented recursor rule RHS and row-inspection specification -/

/-- Global 0-based minor index of constructor `(idx, c)` across primary then auxiliary sorts. -/
abbrev globalMinorIdx := @Model.globalMinorIdx

/-- Expected syntactic right-hand side of a recursor computation rule on abstract `Term` trees.
Pre-conversion oriented recursor rule RHS on `Term` trees (`kernel-end-statement-leap.md` §1.10),
aliasing `Model.OrientedRuleRhs` at `ρ.coord`. -/
abbrev RecursorRuleRhs {ζ : Sigs} {E : Env ζ} (ρ : Roles E) {ι : IndSig}
    (η : Head ζ (.inductive ι)) (decor : IndBlockDecor E η)
    (psRec : List Name) (idx : ι.SortIdx) (c : Fin (ι.allNctors idx)) (rhs : Term) : Prop :=
  Model.OrientedRuleRhs ρ.coord η decor psRec idx c rhs

/-- An inspected safe declaration row matches the type, kind, definition body (for definitions, not opaque rows), inductive layout, and recursor rules of its entry in `E`.
An inspected safe row `row` matches what the calculus defines for its role `rc` in `E`. -/
def RowMatchesEnv {ζ : Sigs} (E : Env ζ) (ρ : Roles E) (row : Row)
    (rc : RoleCoord (ζ := ζ)) : Prop :=
  row.unsafeFlag = false ∧ row.partialFlag = false ∧
  ∃ (_ : row.params.Nodup) (A h : Expr ζ row.params.length 0) (u : Level row.params.length),
    TypedReads E ρ row.params .nil row.type A (.sort u) ∧
    ρ.head row.name (ownLevels row.params.length) = some h ∧
    (E[.nil] ⊢ h : A) ∧
    match row.kind with
    | .axiom => ∃ η, rc = .const .axiom row.params.length η
    | .definition val _ =>
        ∃ η v, rc = .const .def row.params.length η ∧
          TypedReads E ρ row.params .nil val v A ∧ (E[.nil] ⊢ h ≡ v : A)
    | .opaque =>
        ∃ η, rc = .const .opaque row.params.length η
    | .former np ni ctors _ _ nst all _ _ =>
        ∃ (ι : IndSig) (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts),
          rc = .ind η s ∧ row.params.length = ι.nlevels ∧
          np = ι.nparams ∧ ni = ι.nindices s ∧ nst = ι.nnested ∧
          ∃ hc : ctors.length = ι.nctors s,
            (∀ c : Fin ctors.length, ρ.coord ctors[c] = some (.ctor η s (c.cast hc))) ∧
          ∃ ha : all.length = ι.nsorts,
            (∀ s' : Fin all.length, ρ.coord all[s'] = some (.ind η (s'.cast ha)))
    | .ctor ind np nf =>
        ∃ (ι : IndSig) (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts) (c : Fin (ι.nctors s)),
          rc = .ctor η s c ∧ ρ.coord ind = some (.ind η s) ∧
          row.params.length = ι.nlevels ∧ np = ι.nparams ∧ nf = ι.allCtorArity (.inl s) c
    | .recursor np ni nMot nMin rules _ _ =>
        ∃ (ι : IndSig) (η : Head ζ (.inductive ι)) (idx : ι.SortIdx) (decor : IndBlockDecor E η)
          (hps : row.params.length = if decor.onlyProp then ι.nlevels else ι.nlevels + 1),
          rc = .recr η idx ∧ ρ.indDecor η = some decor ∧
          np = ι.nparams ∧ ni = ι.allNindices idx ∧
          nMot = ι.nsorts + ι.nnested ∧
          nMin = Fin.sum ι.nctors + Fin.sum ι.auxNctors ∧
          let ls : Fin ι.nlevels → Level row.params.length := fun j =>
            if hop : decor.onlyProp then
              .param ⟨j.val, by have := j.isLt; simp [hop] at hps; omega⟩
            else
              .param ⟨j.val + 1, by have := j.isLt; simp [hop] at hps; omega⟩
          let l : Level row.params.length :=
            if hop : decor.onlyProp then .zero
            else .param ⟨0, by simp [hop] at hps; omega⟩
          (E[.nil] ⊢ A ≡ (recrHeadSpecWithPerm E η idx ls l decor).type : .sort u) ∧
          ∃ hr : rules.length = ι.allNctors idx,
            ∀ c : Fin rules.length,
              let rule := rules[c]
              let c' : Fin (ι.allNctors idx) := c.cast hr
              rule.nfields = ι.allCtorArity idx c' ∧
              (match hidx : idx with
               | .inl s => ρ.coord rule.ctor = some (.ctor η s (c'.cast (by rw [hidx])))
               | .inr a =>
                   let aux := (E.get η).block.auxSorts a
                   ρ.coord rule.ctor = some (.ctor aux.head aux.sort
                     ((c'.cast (by rw [hidx])).cast aux.nctors_eq.symm))) ∧
              RecursorRuleRhs ρ η decor row.params idx c' rule.rhs ∧
              ∃ rhsExpr,
                TypedReads E ρ row.params .nil rule.rhs rhsExpr
                  (publicRuleRedexPiType E η ls l decor idx c') ∧
                (E[publicRuleRedexCtx E η ls l decor idx c'] ⊢
                  rhsExpr.wkClosed.apps (fun v => .var v) ≡
                    publicRuleSaturatedRedex E η ls l decor idx c' :
                  publicRuleRedexRet E η ls decor idx c')
    | .quotient qk _ _ => ∃ η, rc = quotRole η qk

/-- Soundness of a successful type-inference, weak-head-normalization, or positive definitional-equality query (whose local context is encoded as `n` outer binders).
What a normally returning query establishes at its own post-state `(E, ρ)` and handle
meaning `m` (§1.10). -/
def QueryAnswerHolds {ζ : Sigs} (E : Env ζ) (ρ : Roles E)
    (m : HandleInterp) (ev : Event) : Prop :=
  match ev.call, ev.ret with
  | .inferUnder _ rawPs e n, .Ok res =>
      ∃ ps eTree resTree,
        rawPs.mapM m.name = some ps ∧ m.term e = some eTree ∧ m.term res = some resTree ∧
        ps.Nodup ∧
        ∀ bs body, peelBinders n.val eTree = some (bs, body) →
        ∀ mCtx (Ξ : LocalContext ζ ps.length n.val mCtx),
          PeelTeleReads E ρ ps bs Ξ → LocalContextWF E Ξ →
          ∃ (piDoms : List Term) (resBody : Term) (e' T : Expr ζ ps.length n.val) (uT : Level ps.length),
            peelPis n.val resTree = some (piDoms, resBody) ∧
            ReturnedDomainsMatch E ρ ps Ξ piDoms ∧
            TypedReads E ρ ps Ξ resBody T (.sort uT) ∧
            TypedReads E ρ ps Ξ body e' (T.subst Ξ.letSubst) ∧
            (E[Ξ.toCtx] ⊢ T.subst Ξ.letSubst : .sort uT) ∧
            (E[Ξ.toCtx] ⊢ e'.subst Ξ.letSubst : T.subst Ξ.letSubst)
  | .whnfUnder _ rawPs e n, .Ok res =>
      ∃ ps eTree resTree,
        rawPs.mapM m.name = some ps ∧ m.term e = some eTree ∧ m.term res = some resTree ∧
        ps.Nodup ∧
        ∀ bs body, peelBinders n.val eTree = some (bs, body) →
        ∀ mCtx (Ξ : LocalContext ζ ps.length n.val mCtx),
          PeelTeleReads E ρ ps bs Ξ → LocalContextWF E Ξ →
          ∀ (e' : Expr ζ ps.length n.val) (T : Expr ζ ps.length mCtx),
            Reads E ρ ps Ξ body e' → (E[Ξ.toCtx] ⊢ e'.subst Ξ.letSubst : T) →
            ∃ (lamDoms : List Term) (resBody : Term) (w : Expr ζ ps.length n.val),
              peelLams n.val resTree = some (lamDoms, resBody) ∧
              ReturnedDomainsMatch E ρ ps Ξ lamDoms ∧
              TypedReads E ρ ps Ξ resBody w T ∧
              (E[Ξ.toCtx] ⊢ e'.subst Ξ.letSubst ≡ w.subst Ξ.letSubst : T)
  | .defEqUnder _ rawPs a b n, .Ok true =>
      ∃ ps aTree bTree,
        rawPs.mapM m.name = some ps ∧ m.term a = some aTree ∧ m.term b = some bTree ∧
        ps.Nodup ∧
        ∀ bs₁ body₁ bs₂ body₂,
          peelBinders n.val aTree = some (bs₁, body₁) →
          peelBinders n.val bTree = some (bs₂, body₂) →
          ∀ mCtx (Ξ : LocalContext ζ ps.length n.val mCtx),
            PeelTeleReads E ρ ps bs₁ Ξ → LocalContextWF E Ξ →
            ∀ (e₁ e₂ : Expr ζ ps.length n.val) (T : Expr ζ ps.length mCtx),
              Reads E ρ ps Ξ body₁ e₁ → Reads E ρ ps Ξ body₂ e₂ →
              (E[Ξ.toCtx] ⊢ e₁.subst Ξ.letSubst : T) →
              (E[Ξ.toCtx] ⊢ e₂.subst Ξ.letSubst : T) →
              (E[Ξ.toCtx] ⊢ e₁.subst Ξ.letSubst ≡ e₂.subst Ξ.letSubst : T)
  | _, _ => True

/-- Soundness of a successful `getDecl` inspection against `(E, ρ)` and settled declarations `ds`.
What a normally returning row inspection establishes in `(E, ρ)` at handle meaning `m` and
settled declarations `ds` (§1.10). -/
def InspectAnswerHolds {ζ : Sigs} (E : Env ζ) (ρ : Roles E) (ds : List Decl)
    (m : HandleInterp) (ev : Event) : Prop :=
  match ev.call, ev.ret with
  | .inspect _ (.getDecl rawName), .Ok rawRow =>
      ∃ nm row,
        m.name rawName = some nm ∧ m.readRow rawRow = some row ∧ row.name = nm ∧
        (∀ rc, ρ.coord nm = some rc → RowMatchesEnv E ρ row rc) ∧
        ((∃ d ∈ ds, Decl.safe d = false ∧ nm ∈ Decl.primaryNames d) →
          row.unsafeFlag = true ∨ row.partialFlag = true)
  | _, _ => True

end Leap.Statement
