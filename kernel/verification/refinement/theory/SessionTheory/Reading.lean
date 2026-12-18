module

public import SessionTheory.Heads
public import SessionTheory.Views

/-!
# Binding tables, coordinate denotations and projection companions
-/

@[expose] public section

namespace Leap.SessionTheory

open Metalean Metalean.Checker.Value CategoryTheory Leap.EndStatement

variable {H : Type} (index : H → Nat)

/-! ### Binding tables -/

/-- A binding table over slots `H`: the signed `BindingTable` with placements for
occurrences. -/
structure BindingTable (H : Type) {ζ : Sigs} (E : Env ζ) (pre : punitEnv.as ⟶ E.as) where
  resolve : H → Option Placement
  coord : Placement → Option (RoleCoord (ζ := ζ))
  indDecor : ∀ {ι} (η : Head ζ (.inductive ι)), Option (IndBlockDecor E η)
  coordInj : ∀ o₁ o₂ rc, coord o₁ = some rc → coord o₂ = some rc → o₁ = o₂
  seedPriv : ∀ o rc, coord o = some rc →
    rc.entryIndex ≠ ((Head.here : Head punitSigs (.inductive PUnit.sig)).map pre.sigs).position
  support : Lean.Name → Option Placement

/-! ### Coordinates and named literals -/

/-- Denotation of a `RoleCoord` at universe arguments `us`; `none` on a missing decoration or a
wrong level arity. -/
noncomputable def denoteCoord {ζ : Sigs} (E : Env ζ) {pre : punitEnv.as ⟶ E.as}
    (B : BindingTable H E pre) {ℓ : Nat}
    (rc : RoleCoord (ζ := ζ)) (us : List (Level ℓ)) : Option (Expr ζ ℓ 0) :=
  match rc with
  | .const _ nl η =>
    (listToFinFun us nl).map (.const η)
  | .ind (ι := ι) η s =>
    (listToFinFun us ι.nlevels).map fun ls => (indHeadSpec E η s ls).term
  | .ctor (ι := ι) η s c => do
    let d ← B.indDecor η
    let ls ← listToFinFun us ι.nlevels
    pure (ctorHeadSpec E η s c ls (d.ctorPerm (.inl s) c) (d.srcFields (.inl s) c){ls}).term
  | .recr (ι := ι) η s => do
    let d ← B.indDecor η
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

/-! ### Projection companion -/

/-- Public field `j` is mentioned by a later public field of `dec.srcFields (.inl sSort) c`. -/
def SrcFieldUsed {ζ : Sigs} {E : Env ζ} {ι : IndSig} {η : Head ζ (.inductive ι)}
    (dec : IndBlockDecor E η) (sSort : Fin ι.nsorts) (c : Fin (ι.nctors sSort))
    (j : Nat) : Prop :=
  ∃ (k : Nat) (_hk : k < ι.allCtorArity (.inl sSort) c) (_hjk : j < k),
    ((dec.srcFields (.inl sSort) c).entry (p := ι.nparams + k) (by omega) (by omega)).mentions
      ⟨ι.nparams + j, by omega⟩ = true

/-- Every earlier public field mentioned by a later field admits `GenericProjOK`. -/
def PropProjTelescopeOK {ζ : Sigs} (E : Env ζ) {pre : punitEnv.as ⟶ E.as}
    {ι : IndSig} (η : Head ζ (.inductive ι)) (sSort : Fin ι.nsorts) (c : Fin (ι.nctors sSort))
    (hi : IsEmpty (Fin (ι.nindices sSort))) {ℓ : Nat} (ls : Fin ι.nlevels → Level ℓ)
    (dec : IndBlockDecor E η) (field : Nat) : Prop :=
  ∀ (j : Nat) (_hjf : j < field) (hjt : j < ι.allCtorArity (.inl sSort) c),
    SrcFieldUsed dec sSort c j →
    ∃ v_j : Level ℓ,
      GenericProjOK E η (Head.here.map pre.sigs) sSort c hi ls v_j
        (splitFields ((dec.ctorPerm (.inl sSort) c).toMeta ⟨j, hjt⟩))

/-- Companion to `ExprDenotes` requiring `PropProjTelescopeOK` at every projection node. -/
inductive ProjTeleOK {ζ : Sigs} (E : Env ζ) {pre : punitEnv.as ⟶ E.as}
    (B : BindingTable H E pre) (nodes : Nat → Option (NodeView H)) :
    {ℓ n : Nat} → H → Expr ζ ℓ n → Prop where
  | bound {ℓ n e idx v} :
      nodes (index e) = some (.bound idx) → ProjTeleOK E B nodes e (.var (ℓ := ℓ) (n := n) v)
  | free {ℓ n e fv v} :
      nodes (index e) = some (.free fv) → ProjTeleOK E B nodes e (.var (ℓ := ℓ) (n := n) v)
  | sort {ℓ n e l u} :
      nodes (index e) = some (.sort l) →
      ProjTeleOK E B nodes e (.sort (ζ := ζ) (ℓ := ℓ) (n := n) u)
  | const {ℓ n e cname us t} :
      nodes (index e) = some (.const cname us) → ProjTeleOK E B nodes e (t : Expr ζ ℓ n)
  | natLit {ℓ n e k t} :
      nodes (index e) = some (.natLit k) → ProjTeleOK E B nodes e (t : Expr ζ ℓ n)
  | strLit {ℓ n e s t} :
      nodes (index e) = some (.strLit s) → ProjTeleOK E B nodes e (t : Expr ζ ℓ n)
  | app {ℓ n e f a f' a'} :
      nodes (index e) = some (.app f a) →
      ProjTeleOK E B nodes f f' →
      ProjTeleOK E B nodes a a' →
      ProjTeleOK E B nodes e (.app (ℓ := ℓ) (n := n) f' a')
  | lam {ℓ n e t b t' b'} :
      nodes (index e) = some (.lam t b) →
      ProjTeleOK E B nodes t t' →
      ProjTeleOK E B nodes b b' →
      ProjTeleOK E B nodes e (.lam (ℓ := ℓ) (n := n) t' b')
  | pi {ℓ n e t b t' b'} :
      nodes (index e) = some (.pi t b) →
      ProjTeleOK E B nodes t t' →
      ProjTeleOK E B nodes b b' →
      ProjTeleOK E B nodes e (.forallE (ℓ := ℓ) (n := n) t' b')
  | letE {ℓ n e t v b t' v' b'} :
      nodes (index e) = some (.letE t v b) →
      ProjTeleOK E B nodes t t' →
      ProjTeleOK E B nodes v v' →
      ProjTeleOK E B nodes b b' →
      ProjTeleOK E B nodes e (.letE (ℓ := ℓ) (n := n) t' v' b')
  | proj {ι : IndSig} {η : Head ζ (.inductive ι)} {ℓ n e owner idx s s' occ sSort c hi ls v
      ps_raw fieldIdx dec} :
      nodes (index e) = some (.proj owner idx s) →
      B.resolve owner = some occ → B.coord occ = some (.ind η sSort) →
      B.indDecor η = some dec → (∀ c' : Fin (ι.nctors sSort), c' = c) →
      (hlt : idx < ι.allCtorArity (.inl sSort) c) →
      fieldIdx = splitFields ((dec.ctorPerm (.inl sSort) c).toMeta ⟨idx, hlt⟩) →
      ProjTeleOK E B nodes s s' →
      PropProjTelescopeOK E (pre := pre) η sSort c hi ls dec idx →
      ProjTeleOK E B nodes e
        (canonicalProjTerm E η (Head.here.map pre.sigs) sSort c hi ls v ps_raw fieldIdx
          (ℓ := ℓ) (n := n) s')

end Leap.SessionTheory
