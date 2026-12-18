module

public import SessionTheory.Reading
public import SessionTheory.SigsEmb

/-!
# Raw cell trees, projection motives and row field exchange
-/

@[expose] public section

namespace Leap.SessionTheory

open Metalean Metalean.Checker.Value CategoryTheory Leap.EndStatement Layered.Check

variable {H : Type} (index : H → Nat)

/-! ### Raw cell trees -/

/-- The body of the `k`-th leading Π node of the tree at `e`. -/
inductive PiBodyAt (nodes : Nat → Option (NodeView H)) : H → Nat → H → Prop where
  | zero {e d b} : nodes (index e) = some (.pi d b) → PiBodyAt nodes e 0 b
  | succ {e d b k r} : nodes (index e) = some (.pi d b) → PiBodyAt nodes b k r →
      PiBodyAt nodes e (k + 1) r

/-- The domain of the `k`-th leading Π node of the tree at `e`. -/
inductive PiDomainAt (nodes : Nat → Option (NodeView H)) : H → Nat → H → Prop where
  | zero {e d b} : nodes (index e) = some (.pi d b) → PiDomainAt nodes e 0 d
  | succ {e d b k r} : nodes (index e) = some (.pi d b) → PiDomainAt nodes b k r →
      PiDomainAt nodes e (k + 1) r

/-- The tree at `e` does not mention the bound variable of de Bruijn index `i`. -/
inductive NodesAvoids (nodes : Nat → Option (NodeView H)) : H → Nat → Prop where
  | bound {e j i} : nodes (index e) = some (.bound j) → j ≠ i → NodesAvoids nodes e i
  | free {e x i} : nodes (index e) = some (.free x) → NodesAvoids nodes e i
  | sort {e l i} : nodes (index e) = some (.sort l) → NodesAvoids nodes e i
  | const {e n us i} : nodes (index e) = some (.const n us) → NodesAvoids nodes e i
  | nat {e k i} : nodes (index e) = some (.natLit k) → NodesAvoids nodes e i
  | str {e s i} : nodes (index e) = some (.strLit s) → NodesAvoids nodes e i
  | app {e f a i} : nodes (index e) = some (.app f a) →
      NodesAvoids nodes f i → NodesAvoids nodes a i → NodesAvoids nodes e i
  | lam {e d b i} : nodes (index e) = some (.lam d b) →
      NodesAvoids nodes d i → NodesAvoids nodes b (i + 1) → NodesAvoids nodes e i
  | pi {e d b i} : nodes (index e) = some (.pi d b) →
      NodesAvoids nodes d i → NodesAvoids nodes b (i + 1) → NodesAvoids nodes e i
  | letE {e t v b i} : nodes (index e) = some (.letE t v b) →
      NodesAvoids nodes t i → NodesAvoids nodes v i → NodesAvoids nodes b (i + 1) →
      NodesAvoids nodes e i
  | proj {e n f s i} : nodes (index e) = some (.proj n f s) →
      NodesAvoids nodes s i → NodesAvoids nodes e i

/-- Field `f` of a constructor type at `t` with `np` parameters is used by the rest of the
type: the body after its binder mentions it. -/
def RawUses (nodes : Nat → Option (NodeView H)) (t : H) (np f : Nat) : Prop :=
  ∃ b, PiBodyAt index nodes t (np + f) b ∧ ¬ NodesAvoids index nodes b 0

/-- The strict prefix support of written field `g` of the constructor type at `t`: the earlier
fields its domain mentions, closed under the fields their domains mention. -/
inductive RawSupport (nodes : Nat → Option (NodeView H)) (t : H) (np : Nat) (g : Nat) :
    Nat → Prop where
  | direct {j d} : j < g → PiDomainAt index nodes t (np + g) d →
      ¬ NodesAvoids index nodes d (g - 1 - j) → RawSupport nodes t np g j
  | trans {j j' d} : RawSupport nodes t np g j' → j < j' → PiDomainAt index nodes t (np + j') d →
      ¬ NodesAvoids index nodes d (j' - 1 - j) → RawSupport nodes t np g j

/-! ### Contexts -/

/-- Entrywise convertible contexts of the same length. -/
inductive CtxEquiv {ζ : Sigs} (E : Env ζ) {ℓ : Nat} :
    {n : Nat} → Ctx ζ ℓ 0 n → Ctx ζ ℓ 0 n → Prop where
  | nil : CtxEquiv E .nil .nil
  | snoc {n : Nat} {Γ₁ Γ₂ : Ctx ζ ℓ 0 n} {t₁ t₂ : Expr ζ ℓ n} :
      CtxEquiv E Γ₁ Γ₂ → (E[Γ₁] ⊢ t₁ ≡ t₂ typ) → CtxEquiv E (Γ₁.snoc t₁) (Γ₂.snoc t₂)

/-- The renaming of a variable inclusion, as a substitution. -/
def Ren.toSubst {ζ : Sigs} {ℓ m n : Nat} (ρ : Ren m n) : Subst ζ ℓ m n := fun v => .var (ρ v)

/-! ### Constructor telescopes -/

section Ctor

variable {ζ : Sigs} (E : Env ζ) {ι : IndSig} (η : Head ζ (.inductive ι))

/-- The positional field telescope of constructor `(s, c)` of the block at `η` over the block
parameters. -/
def posFields (s : ι.SortIdx) (c : Fin (ι.allNctors s)) :
    Ctx ζ ι.nlevels ι.nparams (ι.nparams + ι.allCtorArity s c) :=
  (E.allFieldTele η Level.param (fun q => .var ⟨q.val, by have := q.isLt; omega⟩) s c).castEnd
    (by dsimp [IndSig.allCtorArity]; omega)

/-- The completed field exchange of constructor `(s, c)` of the block at `η`: `TypedFieldExchange`
at `E`, `η` with all head rules and the block's own parameters. -/
def RowFieldExchange (dec : IndBlockDecor E η) (s : ι.SortIdx) (c : Fin (ι.allNctors s)) : Prop :=
  let K : HeadRuleSet ζ := .all
  let arity := ι.allCtorArity s c
  let p := dec.ctorPerm s c
  let paramsCtx := (E.get η).block.params
  let pubCtx : Ctx ζ ι.nlevels 0 (ι.nparams + arity) := paramsCtx ++ dec.srcFields s c
  let posCtx : Ctx ζ ι.nlevels 0 (ι.nparams + arity) := paramsCtx ++ posFields E η s c
  let toPubSubst : Subst ζ ι.nlevels (ι.nparams + arity) (ι.nparams + arity) :=
    fun v =>
      if h : v.val < ι.nparams then .var v
      else
        let pos : Fin arity := ⟨v.val - ι.nparams, by omega⟩
        .var ⟨ι.nparams + (p.toLean pos).val, by have := (p.toLean pos).isLt; omega⟩
  let toPosSubst : Subst ζ ι.nlevels (ι.nparams + arity) (ι.nparams + arity) :=
    fun v =>
      if h : v.val < ι.nparams then .var v
      else
        let pub : Fin arity := ⟨v.val - ι.nparams, by omega⟩
        .var ⟨ι.nparams + (p.toMeta pub).val, by have := (p.toMeta pub).isLt; omega⟩
  let psPub : Fin ι.nparams → Expr ζ ι.nlevels (ι.nparams + arity) :=
    fun q => .var ⟨q.val, by have := q.isLt; omega⟩
  let fdsPub : Fin (ι.allCtorNfields s c) → Expr ζ ι.nlevels (ι.nparams + arity) :=
    fun f => .var ⟨ι.nparams + (p.toLean ⟨f.val, by dsimp [arity, IndSig.allCtorArity]; omega⟩).val,
      by have := (p.toLean ⟨f.val, by dsimp [arity, IndSig.allCtorArity]; omega⟩).isLt; omega⟩
  let psPos : Fin ι.nparams → Expr ζ ι.nlevels (ι.nparams + arity) :=
    fun q => .var ⟨q.val, by have := q.isLt; omega⟩
  let fdsPos : Fin (ι.allCtorNfields s c) → Expr ζ ι.nlevels (ι.nparams + arity) :=
    fun f => .var ⟨ι.nparams + f.val, by dsimp [arity, IndSig.allCtorArity]; omega⟩
  CtxWFR E K pubCtx ∧
  CtxWFR E K posCtx ∧
  SubstWFR E K posCtx pubCtx toPubSubst ∧
  SubstWFR E K pubCtx posCtx toPosSubst ∧
  (∀ v : Var (ι.nparams + arity), (toPubSubst v).subst toPosSubst = .var v) ∧
  (∀ v : Var (ι.nparams + arity), (toPosSubst v).subst toPubSubst = .var v) ∧
  (∀ f : Fin arity,
    TypeEqR E K pubCtx
      (pubCtx.get ⟨ι.nparams + (p.toLean f).val, by have := (p.toLean f).isLt; omega⟩)
      ((posCtx.get ⟨ι.nparams + f.val, by have := f.isLt; omega⟩).subst toPubSubst) ∧
    TypeEqR E K posCtx
      (posCtx.get ⟨ι.nparams + f.val, by have := f.isLt; omega⟩)
      ((pubCtx.get ⟨ι.nparams + (p.toLean f).val, by have := (p.toLean f).isLt; omega⟩).subst toPosSubst)) ∧
  (∀ k : Fin (ι.allNindices s),
    (∃ tyPub, DefeqR E K pubCtx
      (E.allTargetIndex η Level.param psPub s c fdsPub k)
      ((E.allTargetIndex η Level.param psPos s c fdsPos k).subst toPubSubst) tyPub) ∧
    (∃ tyPos, DefeqR E K posCtx
      (E.allTargetIndex η Level.param psPos s c fdsPos k)
      ((E.allTargetIndex η Level.param psPub s c fdsPub k).subst toPosSubst) tyPos)) ∧
  (∀ (q : Fin (ι.allCtorNIhs s c)),
    let coreIdx := publicIhCoreIdx dec s c q
    let posField := ι.allCtorIhFieldPos s c coreIdx
    let pubField := p.toLean posField
    TypeEqR E K pubCtx
      (pubCtx.get ⟨ι.nparams + pubField.val, by have := pubField.isLt; omega⟩)
      ((posCtx.get ⟨ι.nparams + posField.val, by have := posField.isLt; omega⟩).subst toPubSubst)) ∧
  (∀ (q₁ q₂ : Fin (ι.allCtorNIhs s c)),
    q₁.val < q₂.val →
    let f₁ := publicIhCoreIdx dec s c q₁
    let f₂ := publicIhCoreIdx dec s c q₂
    (p.toLean (ι.allCtorIhFieldPos s c f₁)).val < (p.toLean (ι.allCtorIhFieldPos s c f₂)).val)

/-- The domain of written field `g` converts to its positional domain over the block parameters
and the written fields of its strict prefix support: `ΓS` is that sub-telescope of `P ++ W`, with
its order-preserving inclusion `incl` into the written prefix `Wg` of length `np + g`; `A` is the
chosen domain of `g` over `ΓS`, and `τ` sends the parameters to themselves and each ordinary
positional variable the positional domain mentions to the `ΓS` variable of its written field. -/
def SupportConv (nodes : Nat → Option (NodeView H)) (t : H) {nl np k : Nat}
    (PW : Ctx ζ nl 0 (np + k)) (posCtx : Ctx ζ nl 0 (np + k)) (p : Perm k) (nf : Nat)
    (g : Fin k) : Prop :=
  ∃ (m : Nat) (ΓS : Ctx ζ nl 0 (np + m)) (incl : Ren (np + m) (np + g))
    (A : Expr ζ nl (np + m)) (τ : Subst ζ nl (np + (p.toMeta g).val) (np + m)),
    (∀ (v : Var (np + m)) (_ : v.val < np), (incl v).val = v.val) ∧
    (∀ v₁ v₂ : Var (np + m), v₁ < v₂ → incl v₁ < incl v₂) ∧
    (∀ (j : Nat) (_ : j < g.val), RawSupport index nodes t np g.val j ↔ ∃ v, (incl v).val = np + j) ∧
    (∀ v : Var (np + m), (ΓS.get v).subst (Ren.toSubst incl) =
      Ctx.get (incl v) (Tele.split (Nat.zero_le _) (k - g.val)
        (PW.castEnd (b' := np + g.val + (k - g.val)) (by have := g.isLt; omega))).1) ∧
    A.subst (Ren.toSubst incl) = PW.entry (Nat.zero_le _) (by have := g.isLt; omega) ∧
    (∀ (v : Var (np + (p.toMeta g).val)) (hv : v.val < np), τ v = .var ⟨v.val, by omega⟩) ∧
    (∀ (q' : Nat) (hq' : q' < (p.toMeta g).val), q' < nf →
      (posCtx.entry (p := np + (p.toMeta g).val) (Nat.zero_le _)
        (by have := (p.toMeta g).isLt; omega)).mentions ⟨np + q', by omega⟩ = true →
      (p.toLean ⟨q', by have := (p.toMeta g).isLt; omega⟩).val < g.val ∧
      RawSupport index nodes t np g.val (p.toLean ⟨q', by have := (p.toMeta g).isLt; omega⟩).val ∧
      RawUses index nodes t np (p.toLean ⟨q', by have := (p.toMeta g).isLt; omega⟩).val ∧
      ∃ v, (incl v).val = np + (p.toLean ⟨q', by have := (p.toMeta g).isLt; omega⟩).val ∧
        τ ⟨np + q', by omega⟩ = .var v) ∧
    (E[ΓS] ⊢ A ≡ (posCtx.entry (p := np + (p.toMeta g).val) (Nat.zero_le _)
        (by have := (p.toMeta g).isLt; omega)).subst τ typ)

/-- The written constructor telescope of a level-zero, index-free, single-constructor member:
the chosen reading `ty` of the stored type at `t` is the written parameters `Pw` and the
decoration's written fields over a terminal `w`, which is this former's head term at the
row's universe parameters applied to exactly the parameter variables and converts to the
saturated former; raw uses of a field are exactly the mentions in the written fields; and
each written domain converts, over the block parameters and the written fields of its strict
prefix support, to its positional domain. -/
def WrittenCtorTele {pre : punitEnv.as ⟶ E.as} (B : BindingTable H E pre)
    (nodes : Nat → Option (NodeView H))
    (t : H) (sSort : Fin ι.nsorts) (c : Fin (ι.nctors sSort)) (hi : IsEmpty (Fin (ι.nindices sSort)))
    (dec : IndBlockDecor E η) (ty : Expr ζ ι.nlevels 0) : Prop :=
  ∃ (Pw : Ctx ζ ι.nlevels 0 ι.nparams)
    (w : Expr ζ ι.nlevels (ι.nparams + ι.allCtorArity (.inl sSort) c)),
    ty = (Pw ++ dec.srcFields (.inl sSort) c).pi w ∧
    CtxEquiv E Pw (E.get η).block.params ∧
    (E[(E.get η).block.params ++ dec.srcFields (.inl sSort) c] ⊢ ok) ∧
    (E[Pw ++ dec.srcFields (.inl sSort) c] ⊢ ok) ∧
    (E[Pw ++ dec.srcFields (.inl sSort) c] ⊢ w ≡
      .ind η sSort Level.param (fun q : Fin ι.nparams => .var ⟨q.val, by omega⟩) hi.elim typ) ∧
    (∃ hd : Expr ζ ι.nlevels 0,
      denoteCoord E B (.ind η sSort) ((List.finRange ι.nlevels).map Level.param) = some hd ∧
      w = hd.wkClosed.apps (fun q : Fin ι.nparams => .var ⟨q.val, by omega⟩)) ∧
    (∀ (f : Nat) (_ : f < ι.allCtorArity (.inl sSort) c),
      RawUses index nodes t ι.nparams f ↔ SrcFieldMentioned (dec.srcFields (.inl sSort) c) f) ∧
    ∀ g : Fin (ι.allCtorArity (.inl sSort) c),
      SupportConv index E nodes t ((E.get η).block.params ++ dec.srcFields (.inl sSort) c)
        ((E.get η).block.params ++ posFields E η (.inl sSort) c)
        (dec.ctorPerm (.inl sSort) c) (ι.allCtorNfields (.inl sSort) c) g

end Ctor

/-! ### Projection motives indexed by the block decoration -/

/-- A block decoration along a head renaming: the same permutations, mapped written fields. -/
def _root_.Leap.EndStatement.IndBlockDecor.mapHead {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂} (r : HeadRen ζ₁ ζ₂)
    {ι : IndSig} {η : Head ζ₁ (.inductive ι)} (d : IndBlockDecor E₁ η) :
    IndBlockDecor E₂ (r.apply η) where
  ctorPerm := d.ctorPerm
  srcFields := fun s c => (d.srcFields s c).mapHead r
  onlyProp := d.onlyProp

/-- The projection motive of every written field of a level-zero, index-free, single-constructor
member of the block at `η` with decoration `dec` is typed at its positional field's sort, given
`GenericProjOK` at every earlier written ordinary field that a later written field mentions. -/
def PropProjMotiveOKForDecor {ζ : Sigs} (E : Env ζ) (pre : punitEnv.as ⟶ E.as)
    {ι : IndSig} (η : Head ζ (.inductive ι)) (dec : IndBlockDecor E η) : Prop :=
  ∀ (sSort : Fin ι.nsorts) (c : Fin (ι.nctors sSort)) (hi : IsEmpty (Fin (ι.nindices sSort)))
    {ℓ : Nat} (ls : Fin ι.nlevels → Level ℓ) (g : Fin (ι.allCtorArity (.inl sSort) c)),
    (E.get η).block.level = .zero →
    (∀ c' : Fin (ι.nctors sSort), c' = c) →
    let p := dec.ctorPerm (.inl sSort) c
    let Wc := dec.srcFields (.inl sSort) c
    let earlier : Prop :=
      ∀ (j : Nat) (hjg : j < g.val) (f : Fin (ι.ctors sSort c).nfields),
        splitFields (p.toMeta ⟨j, by omega⟩) = .inl f →
        SrcFieldMentioned Wc j →
        GenericProjOK E η (Head.here.map pre.sigs) sSort c hi ls
          ((((E.get η).block.ctors sSort c).ordinary f).level{ls}) (.inl f)
    match splitFields (p.toMeta g) with
    | .inl f =>
      earlier →
      E[(E.get η).block.params{ls}.snoc (.ind η sSort ls Subst.id hi.elim)] ⊢
        canonicalProjMotive E η (Head.here.map pre.sigs) sSort c hi ls Subst.id (.inl f) :
        .sort ((((E.get η).block.ctors sSort c).ordinary f).level{ls})
    | .inr r =>
      earlier →
      ∃ u_r : Level ℓ,
        E[(E.get η).block.params{ls}.snoc (.ind η sSort ls Subst.id hi.elim)] ⊢
          canonicalProjMotive E η (Head.here.map pre.sigs) sSort c hi ls Subst.id (.inr r) :
          .sort u_r

/-- The decorated motive clause in every well-formed target of a seed-preserving environment
map, at the mapped decoration. -/
def PropProjMotiveOKMapStable {ζ : Sigs} (E : Env ζ) (pre : punitEnv.as ⟶ E.as)
    {ι : IndSig} (η : Head ζ (.inductive ι)) (dec : IndBlockDecor E η) : Prop :=
  ∀ {ζ₁ : Sigs} {E₁ : Env ζ₁}, EnvWF E₁ → ∀ (pre₁ : punitEnv.as ⟶ E₁.as) (r : HeadRen ζ ζ₁),
    EnvMap E E₁ r →
    r.apply (Head.here.map pre.sigs) = Head.here.map pre₁.sigs →
    PropProjMotiveOKForDecor E₁ pre₁ (r.apply η) (dec.mapHead (E₂ := E₁) r)

/-- The projection-motive invariant: every decorated head satisfies the map-stable decorated
motive clause. -/
def PropProjMotiveOKStable {ζ : Sigs} (E : Env ζ) (pre : punitEnv.as ⟶ E.as)
    (indDecor : ∀ {ι} (η : Head ζ (.inductive ι)), Option (IndBlockDecor E η)) : Prop :=
  ∀ {ι : IndSig} (η : Head ζ (.inductive ι)) (dec : IndBlockDecor E η),
    indDecor η = some dec → PropProjMotiveOKMapStable E pre η dec

end Leap.SessionTheory
