# Milestone 1c, nested support: canonical exposure, `defAuxEnv`, and specialization

Part of [section 5 of the milestone 1c plan](../stateful-layer-m1c.md). The proof is in `theory/Model/Inductive/Exposure.lean`. The excerpts below describe its construction. Lean is cited on `origin/model-m1c` at `147c5d8b94`, under `kernel/verification/refinement/theory/`.

## 1. Canonical head exposure (`ExposeStepCanon`) and `LvlMapEq` bisimulation

In `ExposeStepT` (`Model/Inductive/Generate.lean:25-32`), the δ-branch allows any `V'` satisfying `OpenTermH.LvlMapEq (v.toOpen.substLevels r.params us) V'`. Because `OpenTermH.LvlMapEq` (`Model/Inductive/Syntax.lean:250-262`) only compares `ULevel.eval`, `V'` may syntactically mention a universe parameter outside `ps` (e.g. `imax bogus 0` has `∀ φ, eval = 0`, yet fails `ULevel.Denotes ps`), so an arbitrary `ExposeStepT` step does not guarantee `∃ Y, Reads … y Y`.

The fix requires zero changes to `Generate.lean` or `BlockRows`: define canonical head exposure without the `LvlMapEq` detour, prove soundness on `Reads` for canonical steps, and carry `OpenTermH.LvlMapEq` by bisimulation to the exit (where `BlockEv` / `Installed` supplies a reading in `ps`, and Metalean's `Level.ext` equates semantically equal levels).

```lean
/-- Canonical one-step head exposure (β, ζ, or δ using exact `substLevels` without `LvlMapEq`). -/
def ExposeStepCanon (rows₀ : List Row) (x y : OpenTerm) : Prop :=
  (∃ A b v rest, x.spine = (.lam A b, v :: rest) ∧ y = (b.substOne v 0).apps rest) ∨
  (∃ A v b rest, x.spine = (.letE A v b, rest) ∧ y = (b.substOne v 0).apps rest) ∨
  (∃ n us rest r v h, x.spine = (.const (.name n) us, rest) ∧
    r ∈ rows₀ ∧ r.name = n ∧ r.kind = .definition v h ∧
    r.unsafeFlag = false ∧ r.partialFlag = false ∧ us.length = r.params.length ∧
    y = (v.toOpen.substLevels r.params us).apps rest)

/-- `ExposeStepCanon` is deterministic when `rows₀` has unique names. -/
theorem exposeStepCanon_det {rows₀ : List Row} (hnd : (rows₀.map (·.name)).Nodup)
    {x y₁ y₂ : OpenTerm}
    (h₁ : ExposeStepCanon rows₀ x y₁) (h₂ : ExposeStepCanon rows₀ x y₂) : y₁ = y₂

/-- `.pi` is never an `ExposeStepCanon` redex. -/
theorem exposeStepCanon_not_pi {rows₀ : List Row} {A B y : OpenTerm} :
    ¬ ExposeStepCanon rows₀ (.pi A B) y

/-- `ExposeStepT` bisimulates `ExposeStepCanon` up to `OpenTermH.LvlMapEq`. -/
theorem exposeStepT_to_canon {rows₀ : List Row} {x₀ x y : OpenTerm}
    (hlvl : OpenTermH.LvlMapEq x₀ x) (hstep : ExposeStepT rows₀ x y) :
    ∃ y₀, ExposeStepCanon rows₀ x₀ y₀ ∧ OpenTermH.LvlMapEq y₀ y

/-- `ExposeStepCanon` bisimulates itself up to `OpenTermH.LvlMapEq`. -/
theorem exposeStepCanon_lvlMapEq {rows₀ : List Row} {x₁ x₂ y₁ : OpenTerm}
    (hlvl : OpenTermH.LvlMapEq x₁ x₂) (hstep : ExposeStepCanon rows₀ x₁ y₁) :
    ∃ y₂, ExposeStepCanon rows₀ x₂ y₂ ∧ OpenTermH.LvlMapEq y₁ y₂

/-- `OpenTermH.LvlMapEq` commutes with `.pi` peeling. -/
theorem lvlMapEq_peel {A₁ B₁ x₂ : OpenTerm}
    (hlvl : OpenTermH.LvlMapEq (.pi A₁ B₁) x₂) :
    ∃ A₂ B₂, x₂ = .pi A₂ B₂ ∧ OpenTermH.LvlMapEq A₁ A₂ ∧ OpenTermH.LvlMapEq B₁ B₂ ∧
      ∀ i : Nat, OpenTermH.LvlMapEq (B₁.substOne (.free i) 0) (B₂.substOne (.free i) 0)

/-- `UnannotatesT` respects `OpenTermH.LvlMapEq`. -/
theorem unannotatesT_lvlMapEq {unary binary : List Name} {x₀ x y : OpenTerm}
    (hlvl : OpenTermH.LvlMapEq x₀ x) (hu : UnannotatesT unary binary x y) :
    ∃ y₀, UnannotatesT unary binary x₀ y₀ ∧ OpenTermH.LvlMapEq y₀ y
```

## 2. One-step exposure and unannotation soundness on `Reads`

Define the definition-row reading hypothesis (extracted from `Pred.denotes.reads` at `Model/Pred.lean:133-141`, and lifted along any `Roles.Extends` — in particular satisfied by `(P.E, P.ρ)`, `(bev.fe.pubEnv, pubAxRoles …)`, and `(defAuxEnv …, defAuxRoles …)`):

```lean
/-- Every safe total definition row in `rows₀` has a typed reading and δ-unfolding law in `(E, ρ)`. -/
def DefRowsRead {ζ : Sigs} (E : Env ζ) {pre : punitEnv.as ⟶ E.as}
    (ρ : Roles E pre) (rows₀ : List Row) : Prop :=
  ∀ r ∈ rows₀, ∀ val hints, r.kind = .definition val hints →
    r.unsafeFlag = false → r.partialFlag = false →
    ∃ (rc : RoleCoord (ζ := ζ)) (hnd : r.params.Nodup)
      (ty₀ v₀ : Expr ζ r.params.length 0),
      ρ.coord r.name = some rc ∧
      Reads E .all ρ r.params hnd .nil (fun _ => none) val v₀ ∧
      (E[.nil] ⊢ v₀ : ty₀) ∧
      ∀ {ℓ : Nat} (ls : List (Level ℓ)) (hlen : ls.length = r.params.length)
        (t : Expr ζ ℓ 0),
        let lsFun : Param r.params.length → Level ℓ := fun i => ls[i.val]'(by omega)
        ρ.denote rc ls = some t → (E[.nil] ⊢ t ≡ v₀{lsFun} : ty₀{lsFun})
```

The five reading lemmas:

```lean
/-- `Reads` commutes with `OpenTermH.substOne` (both `snocVar` and `snocLet`, including
`Reads.proj` via `DefeqR.subst` using `hv_ty`). -/
theorem reads_substOne {ζ : Sigs} {E : Env ζ} (hE : EnvWF E) {pre : punitEnv.as ⟶ E.as}
    {ρ : Roles E pre} {ps : List Name} (hnd : ps.Nodup) {priv : Nat → Name}
    {n m : Nat} {Ξ : LocalTele ζ ps.length n m} {φ : Nat → Option (Var n)}
    {A' v' : Expr ζ ps.length n} {b' : Expr ζ ps.length (n + 1)}
    {b v : OpenTerm} (hv_cl : v.ClosedAt 0)
    (hΓ : E[Ξ.toCtx] ⊢ ok)
    (hv_ty : E[Ξ.toCtx] ⊢ v'.subst Ξ.letSubst : A'.subst Ξ.letSubst)
    (hrv : Reads E .all ρ ps hnd Ξ φ (v.close priv) v')
    (hrb : Reads E .all ρ ps hnd (Ξ.snocVar A') (liftFree φ) (b.close priv) b' ∨
           Reads E .all ρ ps hnd (Ξ.snocLet A' v') (liftFree φ) (b.close priv) b') :
    Reads E .all ρ ps hnd Ξ φ ((b.substOne v 0).close priv) (b'.subst (Subst.id.extend v'))

/-- `Reads` commutes with `OpenTermH.substLevels` on closed terms (parallel to `reads_copyLevels`,
`Model/Inductive/ReadsTheory.lean:1301`). -/
theorem reads_substLevels {ζ : Sigs} {E : Env ζ} (hE : EnvWF E) {pre : punitEnv.as ⟶ E.as}
    {ρ : Roles E pre} {ps_r ps : List Name} (hnd_r : ps_r.Nodup) (hnd : ps.Nodup)
    {us : List ULevel} {ls : List (Level ps.length)}
    (hus : List.Forall₂ (ULevel.Denotes ps) us ls) (hlen : us.length = ps_r.length)
    {v : Term} {v₀ : Expr ζ ps_r.length 0}
    (hrv : Reads E .all ρ ps_r hnd_r .nil (fun _ => none) v v₀) :
    let lsFun : Param ps_r.length → Level ps.length := fun i => ls[i.val]'(by omega)
    Reads E .all ρ ps hnd .nil (fun _ => none)
      ((v.toOpen.substLevels ps_r us).close fun _ => .anonymous) (v₀{lsFun})

/-- One-step `ExposeStepCanon` soundness on `Reads` + `Defeq`. -/
theorem reads_exposeStepCanon {ζ : Sigs} {E : Env ζ} (hE : EnvWF E) {pre : punitEnv.as ⟶ E.as}
    {ρ : Roles E pre} {rows₀ : List Row} (hdefs : DefRowsRead E ρ rows₀)
    {ps : List Name} (hnd : ps.Nodup) {priv : Nat → Name}
    {n m : Nat} {Ξ : LocalTele ζ ps.length n m} {φ : Nat → Option (Var n)}
    {x₀ y₀ : OpenTerm} {e : Expr ζ ps.length n} {T : Expr ζ ps.length m}
    (hΓ : E[Ξ.toCtx] ⊢ ok) (hcl : x₀.ClosedAt 0)
    (hstep : ExposeStepCanon rows₀ x₀ y₀)
    (hrx : Reads E .all ρ ps hnd Ξ φ (x₀.close priv) e)
    (hty : E[Ξ.toCtx] ⊢ e.subst Ξ.letSubst : T) :
    y₀.ClosedAt 0 ∧
    ∃ e' : Expr ζ ps.length n,
      Reads E .all ρ ps hnd Ξ φ (y₀.close priv) e' ∧
      (E[Ξ.toCtx] ⊢ e.subst Ξ.letSubst ≡ e'.subst Ξ.letSubst : T)

/-- Corollary: `UnannotatesT` soundness on `Reads` + `Defeq` (each strip is 1 δ + 1/2 β). -/
theorem reads_unannotates {ζ : Sigs} {E : Env ζ} (hE : EnvWF E) {pre : punitEnv.as ⟶ E.as}
    {ρ : Roles E pre} {rows₀ : List Row} (hdefs : DefRowsRead E ρ rows₀)
    {unary binary : List Name} (hg : GadgetsOK rows₀ unary binary)
    {ps : List Name} (hnd : ps.Nodup) {priv : Nat → Name}
    {n m : Nat} {Ξ : LocalTele ζ ps.length n m} {φ : Nat → Option (Var n)}
    {x₀ y₀ : OpenTerm} {e : Expr ζ ps.length n} {T : Expr ζ ps.length m}
    (hΓ : E[Ξ.toCtx] ⊢ ok) (hcl : x₀.ClosedAt 0)
    (hu : UnannotatesT unary binary x₀ y₀)
    (hrx : Reads E .all ρ ps hnd Ξ φ (x₀.close priv) e)
    (hty : E[Ξ.toCtx] ⊢ e.subst Ξ.letSubst : T) :
    y₀.ClosedAt 0 ∧
    ∃ e' : Expr ζ ps.length n,
      Reads E .all ρ ps hnd Ξ φ (y₀.close priv) e' ∧
      (E[Ξ.toCtx] ⊢ e.subst Ξ.letSubst ≡ e'.subst Ξ.letSubst : T)

/-- Two `OpenTermH.LvlMapEq` trees that both read in `ps` have `Defeq`-equal readings
(by `Level.ext` on `ULevel.Denotes`, plus `reads_unique_defeq_gen` at `ReadsTheory.lean:262`). -/
theorem reads_lvlMapEq_defeq {ζ : Sigs} {E : Env ζ} (hE : EnvWF E) {pre : punitEnv.as ⟶ E.as}
    {ρ : Roles E pre} {ps : List Name} (hnd : ps.Nodup) {priv : Nat → Name}
    {n m : Nat} {Ξ : LocalTele ζ ps.length n m} {φ : Nat → Option (Var n)}
    {x₀ x : OpenTerm} {e₀ e : Expr ζ ps.length n} {T : Expr ζ ps.length m}
    (hΓ : E[Ξ.toCtx] ⊢ ok) (hlvl : OpenTermH.LvlMapEq x₀ x)
    (hr₀ : Reads E .all ρ ps hnd Ξ φ (x₀.close priv) e₀)
    (hr : Reads E .all ρ ps hnd Ξ φ (x.close priv) e)
    (hty₀ : E[Ξ.toCtx] ⊢ e₀.subst Ξ.letSubst : T) :
    E[Ξ.toCtx] ⊢ e₀.subst Ξ.letSubst ≡ e.subst Ξ.letSubst : T

/-- Transporting `Reads` across `OpenTermH.LvlMapEq` when the target tree's universe parameters all
belong to `ps` (same `Expr` `e` by `Level.ext` on `ULevel.Denotes`). -/
theorem reads_lvlMapEq_exists {ζ : Sigs} {E : Env ζ} {pre : punitEnv.as ⟶ E.as}
    {ρ : Roles E pre} {ps : List Name} (hnd : ps.Nodup) {priv : Nat → Name}
    {n m : Nat} {Ξ : LocalTele ζ ps.length n m} {φ : Nat → Option (Var n)}
    {x₁ x₂ : OpenTerm} {e : Expr ζ ps.length n}
    (hlvl : OpenTermH.LvlMapEq x₁ x₂)
    (hlevels : Term.LevelsIn ps (x₂.close priv))
    (hr₁ : Reads E .all ρ ps hnd Ξ φ (x₁.close priv) e) :
    Reads E .all ρ ps hnd Ξ φ (x₂.close priv) e

/-- Context-equivalence transport for typed `Reads`: transports binder domains along `CtxEquiv`
(`Leap.SessionTheory.CtxEquiv`, using `hty` to invert binder typing in `lam`/`pi`/`letE`) and
transports `Reads.proj`'s typing premise via `Defeq.subst_congr_of_typed`
(`Metalean/Checker/Value/SubstCongr.lean:405`). -/
theorem reads_ctxEquiv {ζ : Sigs} {E : Env ζ} (hE : EnvWF E) {pre : punitEnv.as ⟶ E.as}
    {ρ : Roles E pre} {ps : List Name} (hnd : ps.Nodup) {n m : Nat}
    {Ξ₁ Ξ₂ : LocalTele ζ ps.length n m} {φ : Nat → Option (Var n)}
    {t : Term} {e : Expr ζ ps.length n} {T : Expr ζ ps.length m}
    (hΓ₁ : E[Ξ₁.toCtx] ⊢ ok) (hΓ₂ : E[Ξ₂.toCtx] ⊢ ok)
    (hctx : CtxEquiv E Ξ₁.toCtx Ξ₂.toCtx)
    (hsub : ∀ v : Var n, ∃ Tv, E[Ξ₁.toCtx] ⊢ Ξ₁.letSubst v ≡ Ξ₂.letSubst v : Tv)
    (hr : Reads E .all ρ ps hnd Ξ₁ φ t e)
    (hty : E[Ξ₁.toCtx] ⊢ e.subst Ξ₁.letSubst : T) :
    Reads E .all ρ ps hnd Ξ₂ φ t e
```

## 3. Transparent auxiliary-definition world (`defAuxEnv`)

In `bev.fe.expEnv`, each `.priv a` is an opaque axiom (`Sig.const .ax`), not convertible to `restoreTerm P b syn bev a` (`StageMaps.lean:915-925`). When N4 works inside the container's ordinary prefix `st.ctorOrdCtx c f.val` (which lacks the entry's recursive fields), `BlockEv` does not supply a typing of the intermediate term `b_m` in `expEnv` over `st.ctorOrdCtx`. Extending `bev.fe.pubEnv` by `r = syn.registry.length` *transparent definitions* (`Entry.def`) defining each `defAuxHead a` as `restoreTerm P b syn bev (Fin.natAdd p a) Level.param` makes `.priv a` definitionally equal to the container application inside `defAuxEnv`, so `PartialRepl.reads_exists` ([partial-replacement.md](partial-replacement.md)) constructs a genuinely typed reading of `b_m` in the ordinary prefix directly from `t_spec`'s reading, and `reads_exposeStepCanon` runs the entry's remaining walk in that exact context.

### 3.1 Exact definitions

Fix `P : Pred`, `b : BlockDecl`, `syn : BlockSyn b`, `bev : BlockEv P b syn`. Let `p := b.types.length`, `r := syn.registry.length`, `ℓ := syn.universes.length`, and `pubSigs := famAxSigs P.ζ ℓ p`, `pubPre := famAxPrefix P.ζ ℓ p`. For each `a : Fin r`, the type and body in `bev.fe.pubEnv` are already given by `StageMaps.lean`:
- `auxDefType a : Expr pubSigs ℓ 0 := (bev.fe.teleTypes (Fin.natAdd p a)).map pubPre`
- `auxDefVal a : Expr pubSigs ℓ 0 := restoreTerm P b syn bev (Fin.natAdd p a) Level.param`
(already proved well-typed in `bev.fe.pubEnv[.nil]` by `restoreAxInst.term_typed`, `StageMaps.lean:945`).

```lean
/-- Signature obtained by appending `k` transparent `.def` entries of level arity `ℓ` to `ζ`. -/
def defAuxSigsAux (ζ : Sigs) (ℓ : Nat) : Nat → Sigs
  | 0 => ζ
  | k + 1 => (defAuxSigsAux ζ ℓ k).snoc (.const .def ℓ)

def defAuxSigs (P : Pred) (b : BlockDecl) (syn : BlockSyn b) : Sigs :=
  defAuxSigsAux (famAxSigs P.ζ syn.universes.length b.types.length)
    syn.universes.length syn.registry.length

/-- Signature inclusion from `ζ` into `defAuxSigsAux ζ ℓ k`. -/
def defAuxSigPre (ζ : Sigs) (ℓ : Nat) : (k : Nat) → (ζ ⟶ defAuxSigsAux ζ ℓ k)
  | 0 => .refl
  | k + 1 => .step (defAuxSigPre ζ ℓ k)

/-- The `a`-th transparent definition head in `defAuxSigsAux ζ ℓ k` (for `a < k`). -/
def defAuxHeadAux (ζ : Sigs) (ℓ : Nat) : (k : Nat) → (a : Fin k) →
    Head (defAuxSigsAux ζ ℓ k) (.const .def ℓ)
  | k + 1, a =>
      if h : a.val = k then Head.here
      else Head.there (defAuxHeadAux ζ ℓ k ⟨a.val, by omega⟩)

def defAuxHead (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (a : Fin syn.registry.length) :
    Head (defAuxSigs P b syn) (.const .def syn.universes.length) :=
  defAuxHeadAux (famAxSigs P.ζ syn.universes.length b.types.length)
    syn.universes.length syn.registry.length a

/-- Environment obtained by appending the first `k` transparent auxiliary definitions to `pubEnv`. -/
def defAuxEnvAux (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn) :
    (k : Nat) → (hk : k ≤ syn.registry.length) →
    Env (defAuxSigsAux (famAxSigs P.ζ syn.universes.length b.types.length) syn.universes.length k)
  | 0, _ => bev.fe.pubEnv
  | k + 1, hk =>
      let prev := defAuxEnvAux P b syn bev k (Nat.le_of_succ_le hk)
      let pre := defAuxSigPre (famAxSigs P.ζ syn.universes.length b.types.length) syn.universes.length k
      let a : Fin syn.registry.length := ⟨k, hk⟩
      let ty := ((bev.fe.teleTypes (Fin.natAdd b.types.length a)).map
        (famAxPrefix P.ζ syn.universes.length b.types.length)).map pre
      let val := (restoreTerm P b syn bev (Fin.natAdd b.types.length a) Level.param).map pre
      prev.snoc (.def ty val)

def defAuxEnv (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn) :
    Env (defAuxSigs P b syn) :=
  defAuxEnvAux P b syn bev syn.registry.length le_rfl

/-- Environment prefix `bev.fe.pubEnv.as ⟶ (defAuxEnv P b syn bev).as`. -/
def pubToDefAuxAux (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn) :
    (k : Nat) → (hk : k ≤ syn.registry.length) →
    bev.fe.pubEnv.as ⟶ (defAuxEnvAux P b syn bev k hk).as
  | 0, _ => .refl
  | k + 1, hk => Env.Prefix.step (pubToDefAuxAux P b syn bev k (Nat.le_of_succ_le hk))

def pubToDefAux (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn) :
    bev.fe.pubEnv.as ⟶ (defAuxEnv P b syn bev).as :=
  pubToDefAuxAux P b syn bev syn.registry.length le_rfl
```

Roles `defAuxRoles` extend `pubAxRoles` (`Model/Inductive/Evidence.lean`) along `pubToDefAux` by mapping each fresh `bev.priv a` to `.const .def syn.universes.length (defAuxHead P b syn a)`:

```lean
def defAuxCoord (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (n : Name) : Option (RoleCoord (ζ := defAuxSigs P b syn)) :=
  match (List.finRange syn.registry.length).find? (fun a => bev.priv a == n) with
  | some a => some (.const .def syn.universes.length (defAuxHead P b syn a))
  | none =>
      ((pubAxRoles P bev.fe bev.primNames_nodup bev.names_fresh).coord n).map
        (RoleCoord.map (pubToDefAux P b syn bev).sigs)

def defAuxRoles (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn) :
    Roles (defAuxEnv P b syn bev)
      ((axPre P.pre (fun s : Fin b.types.length => bev.fe.A (Fin.castAdd syn.registry.length s))
          b.types.length (Nat.le_refl _)) ≫ pubToDefAux P b syn bev) where
  coord := defAuxCoord P b syn bev
  indDecor {ι} η :=
    match classifyDefAuxHead syn.registry.length η with
    | .inl η₀ =>
        ((pubAxRoles P bev.fe bev.primNames_nodup bev.names_fresh).indDecor η₀).map
          (IndBlockDecor.map (pubToDefAux P b syn bev))
    | .inr ⟨_, h⟩ => nomatch h
  coordInj := defAuxCoord_inj P b syn bev
  seedPriv := defAuxCoord_seedPriv P b syn bev

/-- Environment prefix `P.E.as ⟶ (defAuxEnv P b syn bev).as` (`pre := baseToDefAux.sigs`). -/
def baseToDefAux (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn) :
    P.E.as ⟶ (defAuxEnv P b syn bev).as :=
  axEnvPrefix P.E (fun s : Fin b.types.length => bev.fe.A (Fin.castAdd syn.registry.length s))
    b.types.length (Nat.le_refl _) ≫ pubToDefAux P b syn bev

theorem pubToDefAux_extends (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn) :
    Roles.Extends (pubAxRoles P bev.fe bev.primNames_nodup bev.names_fresh)
      (defAuxRoles P b syn bev) (pubToDefAux P b syn bev)

/-- `defAuxRoles` extends `P.ρ` along `baseToDefAux` (`Roles.Extends.trans` of `axRoles_extends`
and `pubToDefAux_extends`, `Model/Inductive/Evidence.lean:118, 231`). -/
theorem baseToDefAux_extends (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn) :
    Roles.Extends P.ρ (defAuxRoles P b syn bev) (baseToDefAux P b syn bev)
```

### 3.2 Unfolding `defAuxEnv` back to `bev.fe.pubEnv` (and `DefeqNoRec`)

Each `defAuxHead a` is a non-recursive definition whose RHS is `restoreTerm … (Fin.natAdd p a)` in `bev.fe.pubEnv`. Unfolding `defAuxHead a` directly at heads produces a signature-eliminating translation `unfoldDefAux : Expr (defAuxSigs P b syn) ℓ' n → Expr pubSigs ℓ' n`:

```lean
/-- Classify a head of `defAuxSigsAux ζ ℓ k` as either a base head of `ζ` or one of the `k`
transparent auxiliary definitions. -/
def classifyDefAuxHead {ζ : Sigs} {ℓ : Nat} :
    (k : Nat) → {sig : Sig} → Head (defAuxSigsAux ζ ℓ k) sig →
    Sum (Head ζ sig) (Σ' (a : Fin k), sig = .const .def ℓ)
  | 0, _, η => .inl η
  | k + 1, _, .here => .inr ⟨Fin.last k, rfl⟩
  | k + 1, _, .there η =>
      match classifyDefAuxHead k η with
      | .inl η₀ => .inl η₀
      | .inr ⟨a, h⟩ => .inr ⟨a.castSucc, h⟩

/-- Unfold every `defAuxHead a` at levels `ls` to `restoreTerm P b syn bev (Fin.natAdd p a) ls`,
leaving all `pubEnv` heads unchanged. -/
def unfoldDefAux (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn) :
    {ℓ' n : Nat} → Expr (defAuxSigs P b syn) ℓ' n →
    Expr (famAxSigs P.ζ syn.universes.length b.types.length) ℓ' n
  | _, _, .var v => .var v
  | _, _, .sort l => .sort l
  | _, _, .const η ls =>
      match classifyDefAuxHead syn.registry.length η with
      | .inl η₀ => .const η₀ ls
      | .inr ⟨a, h⟩ =>
          let ls' : Fin syn.universes.length → Level _ :=
            fun j => ls (cast (by injection h; rfl) j)
          (restoreTerm P b syn bev (Fin.natAdd b.types.length a) ls').wkClosed
  | _, _, .ind η s ls ps is =>
      match classifyDefAuxHead syn.registry.length η with
      | .inl η₀ => .ind η₀ s ls (fun p => unfoldDefAux P b syn bev (ps p))
                     (fun i => unfoldDefAux P b syn bev (is i))
      | .inr ⟨_, h⟩ => nomatch h
  | _, _, .ctor η s c ls ps fds rfs =>
      match classifyDefAuxHead syn.registry.length η with
      | .inl η₀ => .ctor η₀ s c ls (fun p => unfoldDefAux P b syn bev (ps p))
                     (fun f => unfoldDefAux P b syn bev (fds f))
                     (fun r => unfoldDefAux P b syn bev (rfs r))
      | .inr ⟨_, h⟩ => nomatch h
  | _, _, .recr η s ls l ps ms mins is maj =>
      match classifyDefAuxHead syn.registry.length η with
      | .inl η₀ => .recr η₀ s ls l (fun p => unfoldDefAux P b syn bev (ps p))
                     (fun t => unfoldDefAux P b syn bev (ms t))
                     (fun t c => unfoldDefAux P b syn bev (mins t c))
                     (fun i => unfoldDefAux P b syn bev (is i))
                     (unfoldDefAux P b syn bev maj)
      | .inr ⟨_, h⟩ => nomatch h
  | _, _, .quot η l α r =>
      match classifyDefAuxHead syn.registry.length η with
      | .inl η₀ => .quot η₀ l (unfoldDefAux P b syn bev α) (unfoldDefAux P b syn bev r)
      | .inr ⟨_, h⟩ => nomatch h
  | _, _, .quotMk η l α r a =>
      match classifyDefAuxHead syn.registry.length η with
      | .inl η₀ => .quotMk η₀ l (unfoldDefAux P b syn bev α) (unfoldDefAux P b syn bev r)
                     (unfoldDefAux P b syn bev a)
      | .inr ⟨_, h⟩ => nomatch h
  | _, _, .quotLift η l₁ l₂ α r β f h a =>
      match classifyDefAuxHead syn.registry.length η with
      | .inl η₀ => .quotLift η₀ l₁ l₂ (unfoldDefAux P b syn bev α) (unfoldDefAux P b syn bev r)
                     (unfoldDefAux P b syn bev β) (unfoldDefAux P b syn bev f)
                     (unfoldDefAux P b syn bev h) (unfoldDefAux P b syn bev a)
      | .inr ⟨_, h⟩ => nomatch h
  | _, _, .quotInd η l α r β f a =>
      match classifyDefAuxHead syn.registry.length η with
      | .inl η₀ => .quotInd η₀ l (unfoldDefAux P b syn bev α) (unfoldDefAux P b syn bev r)
                     (unfoldDefAux P b syn bev β) (unfoldDefAux P b syn bev f)
                     (unfoldDefAux P b syn bev a)
      | .inr ⟨_, h⟩ => nomatch h
  | _, _, .app f a => .app (unfoldDefAux P b syn bev f) (unfoldDefAux P b syn bev a)
  | _, _, .lam t body => .lam (unfoldDefAux P b syn bev t) (unfoldDefAux P b syn bev body)
  | _, _, .forallE t body => .forallE (unfoldDefAux P b syn bev t) (unfoldDefAux P b syn bev body)
  | _, _, .letE t v body =>
      .letE (unfoldDefAux P b syn bev t) (unfoldDefAux P b syn bev v) (unfoldDefAux P b syn bev body)

def unfoldDefAuxCtx (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {ℓ' a' b' : Nat} : Ctx (defAuxSigs P b syn) ℓ' a' b' →
    Ctx (famAxSigs P.ζ syn.universes.length b.types.length) ℓ' a' b'
  | .nil => .nil
  | .snoc Γ A => .snoc (unfoldDefAuxCtx P b syn bev Γ) (unfoldDefAux P b syn bev A)
```

Soundness and reflection lemmas for `defAuxEnv`:

```lean
theorem defAuxEnv_envWF {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs) :
    EnvWF (defAuxEnv P b syn bev)

theorem defAuxEnv_defRowsRead :
    DefRowsRead (defAuxEnv P b syn bev) (defAuxRoles P b syn bev) P.rows

theorem unfoldDefAux_pub {ℓ' n : Nat}
    (e : Expr (famAxSigs P.ζ syn.universes.length b.types.length) ℓ' n) :
    unfoldDefAux P b syn bev (e.map (pubToDefAux P b syn bev).sigs) = e

/-- `unfoldDefAux` preserves every `Defeq` rule of `defAuxEnv` into `bev.fe.pubEnv`
(δ on `defAuxHead a` maps to `Defeq.refl` because `unfoldDefAux` replaces `.const (defAuxHead a) ls`
with `(restoreTerm … (Fin.natAdd p a) ls).wkClosed`, identical to the unfolded RHS!). -/
theorem unfoldDefAux_defeq {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    {ℓ' n : Nat} {Γ : Ctx (defAuxSigs P b syn) ℓ' 0 n}
    {e₁ e₂ T : Expr (defAuxSigs P b syn) ℓ' n}
    (h : (defAuxEnv P b syn bev)[Γ] ⊢ e₁ ≡ e₂ : T) :
    bev.fe.pubEnv[unfoldDefAuxCtx P b syn bev Γ] ⊢
      unfoldDefAux P b syn bev e₁ ≡ unfoldDefAux P b syn bev e₂ :
      unfoldDefAux P b syn bev T

/-- Composing `primMap ∘ unfoldDefAux` transports `defAuxEnv` directly to `DefeqNoRec P.E I`. -/
theorem defAux_to_noRec {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    {n : Nat} {Γ : Ctx (defAuxSigs P b syn) syn.universes.length 0 n}
    {e₁ e₂ T : Expr (defAuxSigs P b syn) syn.universes.length n}
    (h : (defAuxEnv P b syn bev)[Γ] ⊢ e₁ ≡ e₂ : T) :
    DefeqNoRec P.E (blockOf P b syn bev)
      (primMapCtx P b syn bev (unfoldDefAuxCtx P b syn bev Γ))
      (primMap P b syn bev (unfoldDefAux P b syn bev e₁))
      (primMap P b syn bev (unfoldDefAux P b syn bev e₂))
      (primMap P b syn bev (unfoldDefAux P b syn bev T))

/-- Meet a `defAuxEnv` reading `hr` in `Γ` with a predecessor `P.E` reading `hr₀` in `Γ₂`
(typically `ordCtx` from `reads_collapse_gen`, `FieldExchange.lean:2150-2200`) moved up by
weakening along `ι : Ren n₂ n`.

Proof: lift `hr₀` and `hty₀` into `defAuxEnv` via `Reads.map (baseToDefAux_extends P b syn bev)`
(`Model/Reads.lean:390`, `localTeleMap_ofCtx`), rename along `ι` inside `defAuxEnv` via
`reads_rename_ofCtx` (`RecBuild.lean:238`, using `hΓ₂.map`, `hι`, `hφ`, `hty₀.map`, and
`hcl` lifted across `close`), rewrite `(e₀.map pre).rename ι = (e₀.rename ι).map pre`, and apply
`reads_unique_defeq_gen` (`ReadsTheory.lean:262`) at `Γ` with both contexts equal. -/
theorem defAux_reads_meet {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    {n₂ n : Nat} {Γ₂ : Ctx P.ζ syn.universes.length 0 n₂}
    {Γ : Ctx (defAuxSigs P b syn) syn.universes.length 0 n} (ι : Ren n₂ n)
    (hΓ₂ : P.E[Γ₂] ⊢ ok) (hΓ : (defAuxEnv P b syn bev)[Γ] ⊢ ok)
    (hι : (defAuxEnv P b syn bev)[Γ] ⊢ (fun v => .var (ι v)) ⊣
      Γ₂.map (baseToDefAux P b syn bev).sigs)
    {φ₂ : Nat → Option (Var n₂)} {φ : Nat → Option (Var n)}
    (hφ : ∀ y v, φ₂ y = some v → φ y = some (ι v))
    {x : OpenTerm} (hcl : x.ClosedAt 0)
    {e₀ T₀ : Expr P.ζ syn.universes.length n₂}
    {e T : Expr (defAuxSigs P b syn) syn.universes.length n}
    (hr₀ : Reads P.E .all P.ρ syn.universes bev.universes_nodup (.ofCtx Γ₂) φ₂ (x.close bev.priv) e₀)
    (hty₀ : P.E[Γ₂] ⊢ e₀ : T₀)
    (hr : Reads (defAuxEnv P b syn bev) .all (defAuxRoles P b syn bev) syn.universes
      bev.universes_nodup (.ofCtx Γ) φ (x.close bev.priv) e)
    (hty : (defAuxEnv P b syn bev)[Γ] ⊢ e : T) :
    (defAuxEnv P b syn bev)[Γ] ⊢ e ≡ (e₀.rename ι).map (baseToDefAux P b syn bev).sigs : T

/-- Any expression renamed along `ι` avoids every variable `mask` marks `true` outside `ι`'s range
(used with `defAux_reads_meet` to obtain `avoidsVar` / `TeleAvoidsChild` without strengthening). -/
theorem Expr.avoidsVar_rename {ζ : Sigs} {ℓ n₂ n : Nat} {mask : Var n → Bool} (ι : Ren n₂ n)
    (h : ∀ v, mask (ι v) = false) (e₀ : Expr ζ ℓ n₂) : (e₀.rename ι).avoidsVar mask = true
```

## 4. Container specialization (`specOpen`) and commutation with walks

To specialize a container's opened constructor term (over container universe names `kLevels`, container parameter free IDs `P_K`, and container field/binder free IDs) into the entry's scope (at `rawLevels`, opened parameter trees `ps_a`, and entry free IDs via `fl : Nat → Nat`), define `specOpen` directly on `OpenTerm`:

```lean
/-- Specialize an `OpenTerm` from a container's opened constructor scope:
1. substitute container universe parameters `kLevels ↦ us` (`ULevel.subst`),
2. replace each container parameter free ID `x` with `θ x = some p` (closed, `ClosedAt 0`),
3. rename every other free ID `x` to `fl x`. -/
def specOpen (kLevels : List Name) (us : List ULevel)
    (θ : Nat → Option OpenTerm) (fl : Nat → Nat) : OpenTerm → OpenTerm
  | .bound i => .bound i
  | .free x => match θ x with
      | some p => p
      | none => .free (fl x)
  | .sort l => .sort (l.subst kLevels us)
  | .const hd ls => .const hd (ls.map (ULevel.subst kLevels us))
  | .app f a => .app (specOpen kLevels us θ fl f) (specOpen kLevels us θ fl a)
  | .lam t b => .lam (specOpen kLevels us θ fl t) (specOpen kLevels us θ fl b)
  | .pi t b => .pi (specOpen kLevels us θ fl t) (specOpen kLevels us θ fl b)
  | .letE t v b =>
      .letE (specOpen kLevels us θ fl t) (specOpen kLevels us θ fl v) (specOpen kLevels us θ fl b)
  | .proj o i s => .proj o i (specOpen kLevels us θ fl s)
  | .natLit k => .natLit k
  | .strLit s => .strLit s
```

When every `p` in the range of `θ` satisfies `p.ClosedAt 0`, `specOpen` commutes with every operation of a field walk:

```lean
theorem specOpen_closedAt (hθ : ∀ x p, θ x = some p → p.ClosedAt 0) {d : Nat} {t : OpenTerm}
    (hcl : t.ClosedAt d) : (specOpen kLevels us θ fl t).ClosedAt d

theorem specOpen_shift (hθ : ∀ x p, θ x = some p → p.ClosedAt 0) (n : Nat) (t : OpenTerm) :
    specOpen kLevels us θ fl (t.shift n) = (specOpen kLevels us θ fl t).shift n

theorem specOpen_substOne (hθ : ∀ x p, θ x = some p → p.ClosedAt 0) (b v : OpenTerm) (d : Nat) :
    specOpen kLevels us θ fl (b.substOne v d) =
      (specOpen kLevels us θ fl b).substOne (specOpen kLevels us θ fl v) d

theorem specOpen_apps (f : OpenTerm) (xs : List OpenTerm) :
    specOpen kLevels us θ fl (f.apps xs) =
      (specOpen kLevels us θ fl f).apps (xs.map (specOpen kLevels us θ fl))

theorem specOpen_substLevels (hnd : ps_r.Nodup) (hlen : ws.length = ps_r.length)
    (v : Term) (hv_noFree : ∀ x, v.toOpen.freeIn x = false)
    (hv_lvl : Term.LevelsIn ps_r v) :
    specOpen kLevels us θ fl (v.toOpen.substLevels ps_r ws) =
      v.toOpen.substLevels ps_r (ws.map (ULevel.subst kLevels us))

/-- `specOpen` commutes with `ExposeStepCanon` (β and ζ by `specOpen_substOne` + `specOpen_apps`;
δ by `specOpen_substLevels` because every definition row in `rows₀` is closed and free-variable-free). -/
theorem specOpen_exposeStepCanon (hθ : ∀ x p, θ x = some p → p.ClosedAt 0)
    (hrows : ∀ r ∈ rows₀, ∀ v h, r.kind = .definition v h →
      r.unsafeFlag = false → r.partialFlag = false →
      r.params.Nodup ∧ Term.LevelsIn r.params v ∧ ∀ x, v.toOpen.freeIn x = false)
    {x y : OpenTerm} (hstep : ExposeStepCanon rows₀ x y) :
    ExposeStepCanon rows₀ (specOpen kLevels us θ fl x) (specOpen kLevels us θ fl y)

/-- `UnannotatesT` is total (terminating by structural size of `x`). -/
theorem unannotatesT_total (unary binary : List Name) (x : OpenTerm) :
    ∃ y, UnannotatesT unary binary x y

/-- `specOpen` preserves every `gadgetArg` step (each strip has a `.const` head, never `.free`),
so composing with any `UnannotatesT` on `specOpen y` gives `UnannotatesT` on `specOpen x`
unconditionally (even when `θ` substitutes a gadget at a `.free` head of `y`). Together with
`unannotatesT_total` and `reads_unannotates`, this gives `TypeEq` between `specOpen x` and
`specOpen y` via their common maximal unannotation `y'`. -/
theorem specOpen_unannotates {unary binary : List Name} {x y y' : OpenTerm}
    (hu : UnannotatesT unary binary x y)
    (hu' : UnannotatesT unary binary (specOpen kLevels us θ fl y) y') :
    UnannotatesT unary binary (specOpen kLevels us θ fl x) y'

/-- `specOpen` commutes with `.pi`-peeling (for any fresh binder ID `i` with `θ i = none`). -/
theorem specOpen_peel (hθ : ∀ x p, θ x = some p → p.ClosedAt 0) {i : Nat} (hi : θ i = none)
    (B : OpenTerm) :
    specOpen kLevels us θ fl (B.substOne (.free i) 0) =
      (specOpen kLevels us θ fl B).substOne (.free (fl i)) 0

/-- `univCopy` agrees semantically (`ULevel.eval`) with `ULevel.subst`. -/
theorem univCopy_lvlEq {ps : List Name} {ls : List RawUniv} {u u' : RawUniv} {r : Bool}
    (hnd : ps.Nodup) (hlen : ls.length = ps.length)
    (hcopy : univCopy ps ls u = some (u', r)) :
    ∀ φ, (ULevel.ofRaw u').eval φ = ((ULevel.ofRaw u).subst ps (ls.map ULevel.ofRaw)).eval φ

/-- `specOpen` on a closed `DExpr` opened at `P_K ++ fieldIds_K` is `OpenTermH.LvlMapEq` to
`DExpr.copyLevels` + `DExpr.instTerms` opened at `P ++ fieldIds_b` (linking `specOpen` to
the registry's `specializedCtorBodies`, which use `DExpr.copyLevels` / `univCopy`). -/
theorem specOpen_lvlMapEq_copyLevels_instTerms
    {kLevels : List Name} (hndK : kLevels.Nodup)
    {ls : List RawUniv} (hlen : ls.length = kLevels.length)
    {np_c k : Nat} {absParams : List (DExpr SessionHead)} (hps : absParams.length = np_c)
    {P : List OpenBinderT} {P_K fieldIds_K fieldIds_b : List Nat}
    (hPK : P_K.length = np_c) (hfk : fieldIds_K.length = k) (hfb : fieldIds_b.length = k)
    (hnd_K : (P_K ++ fieldIds_K).Nodup)
    (habs_cl : ∀ p ∈ absParams, (dexprToOpen p).ClosedAt P.length)
    (θ : Nat → Option OpenTerm) (fl : Nat → Nat)
    (hθ : ∀ q : Fin np_c,
      θ (P_K[q.val]'(by omega)) = some (dexprOpenAt P (absParams[q.val]'(by omega))))
    (hθ_none : ∀ x ∈ fieldIds_K, θ x = none)
    (hfl : ∀ j : Fin k, fl (fieldIds_K[j.val]'(by omega)) = fieldIds_b[j.val]'(by omega))
    {d d_copy : DExpr SessionHead}
    (hd_cl : (dexprToOpen d).ClosedAt (np_c + k))
    (hcopy : DExpr.copyLevels kLevels ls d = some d_copy) :
    OpenTermH.LvlMapEq
      (specOpen kLevels (ls.map ULevel.ofRaw) θ fl
        (openAtDepth 0 (P_K ++ fieldIds_K) (dexprToOpen d)))
      (openAtDepth 0 fieldIds_b (openAtDepth k (P.map Prod.fst)
        (dexprToOpen (DExpr.instTerms absParams k d_copy))))

/-- Closing/opening bridge on `Reads`: reading a closed `DExpr` with `φ = fun _ => none` is
equivalent to reading `openAtDepth 0 xs (dexprToOpen d)` with `localMapT xs n`. -/
theorem reads_openAtDepth_iff {ζ : Sigs} {E : Env ζ} {pre : punitEnv.as ⟶ E.as}
    {ρ : Roles E pre} {ps : List Name} (hnd : ps.Nodup) (priv : Nat → Name)
    {n m : Nat} {Ξ : LocalTele ζ ps.length n m} {xs : List Nat}
    (hxs : xs.length = n) (hndXs : xs.Nodup)
    {d : DExpr SessionHead} (hd_cl : (dexprToOpen d).ClosedAt n)
    {e : Expr ζ ps.length n} :
    Reads E .all ρ ps hnd Ξ (fun _ => none) (dexprToTerm priv d) e ↔
      Reads E .all ρ ps hnd Ξ (localMapT xs n) ((openAtDepth 0 xs (dexprToOpen d)).close priv) e

/-- Closing does not depend on the private names for a term without a private head. -/
theorem OpenTerm.close_congr {priv₁ priv₂ : Nat → Name} {x : OpenTerm}
    (h : ∀ a, OpenTerm.mentions [SessionHead.priv a] x = false) : x.close priv₁ = x.close priv₂

/-- `specOpen` transports typed `Reads P.E` (on a closed container-scope `DExpr` opened at
`P_K ++ fieldIds_K`) to `Reads (defAuxEnv …)` at `syn.P ++ fieldIds_b`.
Proof: convert `hrK` to `φ = fun _ => none` via `reads_openAtDepth_iff`, apply `reads_copyLevels`
and `reads_instTerms` (`ReadsTheory.lean:1301, 1734`, using `hty` and `EntryReadsT` for `absParams`),
open back via `reads_openAtDepth_iff`, transport across `specOpen_lvlMapEq_copyLevels_instTerms` via
`reads_lvlMapEq_exists`, and lift along `pubToDefAux` via `Reads.map`. Every tree is closed with `bev.priv`, hypotheses and
conclusion alike, which is also how `EntryReadsT` closes the parameter trees; a caller whose reading of a
container tree is closed with other private names (the container's own installing step) rewrites it by
`OpenTerm.close_congr`, since a row's tree has no private head. -/
theorem specOpen_reads {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (a : Fin syn.registry.length) {kLevels : List Name} (hndK : kLevels.Nodup)
    (hkl : kLevels.length = (bev.entry a).J.nlevels)
    (hus : List.Forall₂ (ULevel.Denotes syn.universes)
      ((syn.registry[a]).key.rawLevels.map ULevel.ofRaw)
      (List.ofFn fun j => (bev.entry a).us (j.cast hkl)))
    {k : Nat} {Δ_K : Ctx P.ζ (bev.entry a).J.nlevels (bev.entry a).J.nparams ((bev.entry a).J.nparams + k)}
    (hΔ_K : TeleWF P.E (fun _ => True) (P.E.get (bev.entry a).η).block.params Δ_K)
    {d : DExpr SessionHead}
    (hd_cl : (dexprToOpen d).ClosedAt ((bev.entry a).J.nparams + k))
    (hd_lvl : Term.LevelsIn kLevels (dexprToTerm bev.priv d))
    {e_K T_K : Expr P.ζ kLevels.length ((bev.entry a).J.nparams + k)}
    {P_K fieldIds_K fieldIds_b : List Nat} (hPK : P_K.length = (bev.entry a).J.nparams)
    (hfk : fieldIds_K.length = k) (hfb : fieldIds_b.length = k)
    (hnd_K : (P_K ++ fieldIds_K).Nodup) (hnd_b : (syn.P.map Prod.fst ++ fieldIds_b).Nodup)
    (θ : Nat → Option OpenTerm) (fl : Nat → Nat)
    (hθ : ∀ q : Fin (bev.entry a).J.nparams,
      θ (P_K[q.val]'(by omega)) = some (dexprOpenAt syn.P ((syn.registry[a]).key.abstractedParams[q.val]'(by omega))))
    (hθ_none : ∀ x ∈ fieldIds_K, θ x = none)
    (hfl : ∀ j : Fin k, fl (fieldIds_K[j.val]'(by omega)) = fieldIds_b[j.val]'(by omega))
    (hrK : Reads P.E .all P.ρ kLevels hndK
      (LocalTele.ofCtx (hkl ▸ ((P.E.get (bev.entry a).η).block.params ++ Δ_K)))
      (localMapT (P_K ++ fieldIds_K) ((bev.entry a).J.nparams + k))
      ((openAtDepth 0 (P_K ++ fieldIds_K) (dexprToOpen d)).close bev.priv) e_K)
    (hty : P.E[hkl ▸ ((P.E.get (bev.entry a).η).block.params ++ Δ_K)] ⊢ e_K : T_K) :
    let e := bev.entry a
    let prePub := famAxPrefix P.ζ syn.universes.length b.types.length
    let Ξ_pub := LocalTele.ofCtx
      (bev.fe.paramsUp b.types.length ++ Ctx.substN e.d k ((Δ_K.map prePub){e.us}))
    let Ξ_def := localTeleMap (pubToDefAux P b syn bev).sigs Ξ_pub
    let t_spec := specOpen kLevels ((syn.registry[a]).key.rawLevels.map ULevel.ofRaw) θ fl
      (openAtDepth 0 (P_K ++ fieldIds_K) (dexprToOpen d))
    Reads (defAuxEnv P b syn bev) .all (defAuxRoles P b syn bev)
      syn.universes bev.universes_nodup Ξ_def
      (localMapT (syn.P.map Prod.fst ++ fieldIds_b) (bev.fe.np + k))
      (t_spec.close bev.priv)
      ((((e_K.map prePub){hkl ▸ e.us}).subst (Subst.liftN e.d k)).map (pubToDefAux P b syn bev).sigs)
```
