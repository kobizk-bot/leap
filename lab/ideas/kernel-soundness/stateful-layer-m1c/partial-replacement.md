# Milestone 1c, nested support: partial replacement (`PartialRepl`)

Part of [section 5 of the milestone 1c plan](../stateful-layer-m1c.md). The proof is in `theory/Model/Inductive/PartialRepl.lean`. The excerpts below describe its construction. Lean is cited on `origin/model-m1c` at `147c5d8b94`, under `kernel/verification/refinement/theory/`.

## 1. Definition

Working on `OpenTerm` with the block's parameters `P : List OpenBinderT` opened as `.free` variables makes partial replacement independent of binder depth: every entry's opened parameter tree `dexprOpenAt P p` is `ClosedAt 0` and scoped strictly inside `P.map Prod.fst`.

```lean
/-- Convert a `DExpr SessionHead` to an `OpenTerm` structurally (inverse of `OpenTerm.toClosedDExpr`
on closed terms). -/
def dexprToOpen : DExpr SessionHead → OpenTerm
  | .bound i => .bound i
  | .sort u => .sort (ULevel.ofRaw u)
  | .const hd us => .const hd (us.map ULevel.ofRaw)
  | .app f a => .app (dexprToOpen f) (dexprToOpen a)
  | .lam t b => .lam (dexprToOpen t) (dexprToOpen b)
  | .pi t b => .pi (dexprToOpen t) (dexprToOpen b)
  | .letE t v b => .letE (dexprToOpen t) (dexprToOpen v) (dexprToOpen b)
  | .proj o i s => .proj o i (dexprToOpen s)
  | .natLit k => .natLit k
  | .strLit s => .strLit s

/-- Open the `xs.length` outer block parameters sitting immediately above `cb` inner binders. -/
def openAtDepth (cb : Nat) (xs : List Nat) (t : OpenTerm) : OpenTerm :=
  t.mapVars
    (fun d i =>
      if h : cb + d ≤ i ∧ i - (cb + d) < xs.length then
        .free (xs[xs.length - 1 - (i - (cb + d))]'(by omega))
      else .bound i)
    (fun _ x => .free x) 0

/-- Open a registry entry's abstracted parameter tree (`cb = 0`) at the block parameter IDs `P`. -/
def dexprOpenAt (P : List OpenBinderT) (d : DExpr SessionHead) : OpenTerm :=
  openAtDepth 0 (P.map Prod.fst) (dexprToOpen d)

/-- "Some hits replaced": `b` is obtained from `s` by replacing zero or more container applications
matching entries `a : Fin reg.length` with `.priv a` applied to `P` and recursively related
trailing arguments `rest_b`. Allowing `Forall₂ PartialRepl` on `rest_s`/`rest_b` keeps the relation
closed under `substOne` and `ExposeStepCanon` after β-reduction. -/
inductive PartialRepl (P : List OpenBinderT) (lsB : List ULevel) (reg : Registry) :
    OpenTerm → OpenTerm → Prop where
  | hit {a : Fin reg.length} {rest_s rest_b : List OpenTerm} :
      let key := reg[a].key
      let ps_a := key.abstractedParams.map (dexprOpenAt P)
      List.Forall₂ (PartialRepl P lsB reg) rest_s rest_b →
      PartialRepl P lsB reg
        ((.const (.name key.containerOcc) (key.rawLevels.map ULevel.ofRaw)).apps (ps_a ++ rest_s))
        ((.const (.priv a.val) lsB).apps (OpenTermH.vars P ++ rest_b))
  | bound {i} : PartialRepl P lsB reg (.bound i) (.bound i)
  | free {x} : PartialRepl P lsB reg (.free x) (.free x)
  | sort {l} : PartialRepl P lsB reg (.sort l) (.sort l)
  | const {hd us} : PartialRepl P lsB reg (.const hd us) (.const hd us)
  | natLit {k} : PartialRepl P lsB reg (.natLit k) (.natLit k)
  | strLit {s} : PartialRepl P lsB reg (.strLit s) (.strLit s)
  | app {f f' a a'} : PartialRepl P lsB reg f f' → PartialRepl P lsB reg a a' →
      PartialRepl P lsB reg (.app f a) (.app f' a')
  | lam {t t' b b'} : PartialRepl P lsB reg t t' → PartialRepl P lsB reg b b' →
      PartialRepl P lsB reg (.lam t b) (.lam t' b')
  | pi {t t' b b'} : PartialRepl P lsB reg t t' → PartialRepl P lsB reg b b' →
      PartialRepl P lsB reg (.pi t b) (.pi t' b')
  | letE {t t' v v' b b'} : PartialRepl P lsB reg t t' → PartialRepl P lsB reg v v' →
      PartialRepl P lsB reg b b' → PartialRepl P lsB reg (.letE t v b) (.letE t' v' b')
  | proj {o i s s'} : PartialRepl P lsB reg s s' →
      PartialRepl P lsB reg (.proj o i s) (.proj o i s')
```

## 2. Structural, simulation, and collapse lemmas

Fix `P : List OpenBinderT`, `lsB : List ULevel`, `reg : Registry`, and `rows₀ : List Row` with `(rows₀.map (·.name)).Nodup`. The two registry preconditions hold immediately from `BlockLayoutPos`:
- `hregClosed : ∀ a : Fin reg.length, ∀ p ∈ reg[a].key.abstractedParams, (dexprOpenAt P p).ClosedAt 0 ∧ ScopedT (P.map Prod.fst) (dexprOpenAt P p)`
- `hregFormer : ∀ a : Fin reg.length, ∃ r ∈ rows₀, r.name = reg[a].key.containerOcc ∧ r.kind.isFormer = true`

```lean
-- Basic closure (1–5):
theorem PartialRepl.refl (e : OpenTerm) : PartialRepl P lsB reg e e

theorem PartialRepl.apps {f f' : OpenTerm} {xs ys : List OpenTerm}
    (hf : PartialRepl P lsB reg f f') (hxs : List.Forall₂ (PartialRepl P lsB reg) xs ys) :
    PartialRepl P lsB reg (f.apps xs) (f'.apps ys)

theorem PartialRepl.shift (hregClosed) {s b : OpenTerm} (h : PartialRepl P lsB reg s b) (n : Nat) :
    PartialRepl P lsB reg (s.shift n) (b.shift n)

theorem PartialRepl.substOne (hregClosed) {s b v v' : OpenTerm}
    (hs : PartialRepl P lsB reg s b) (hv : PartialRepl P lsB reg v v') (d : Nat) :
    PartialRepl P lsB reg (s.substOne v d) (b.substOne v' d)

theorem PartialRepl.abstractOne (hregClosed) {s b : OpenTerm}
    (hs : PartialRepl P lsB reg s b) {x : Nat} (hx : x ∉ P.map Prod.fst) :
    PartialRepl P lsB reg (s.abstractOne x) (b.abstractOne x)

-- Helper for (6): `DExpr.abstractParam` shifts block parameters from depth `cb` to depth `0`.
theorem openAtDepth_abstractParam {np cb : Nat} {xs : List Nat} (hxs : xs.length = np)
    {d d' : DExpr SessionHead} (h : DExpr.abstractParam np cb 0 d = some d') :
    openAtDepth cb xs (dexprToOpen d) = openAtDepth 0 xs (dexprToOpen d')

-- Entry from `ReplaceBodyAt` (6):
theorem PartialRepl.of_replaceBodyAt
    {containers primary} {np cb : Nat} {e out σ τ}
    (hnp : P.length = np)
    (hcat : ∀ hd ci, containers hd = some ci →
      hd = .name ci.occ ∧ ci.siblingOccs[ci.sortIdx]? = some ci.occ)
    (hrb : ReplaceBodyAt containers primary SessionHead.priv sessionLitSupport np
      (lsB.map ULevel.toRaw) cb e σ out τ)
    (hσ : σ.1 <+: reg) (hτ : τ.1 <+: reg) :
    PartialRepl P lsB reg
      (openAtDepth cb (P.map Prod.fst) (dexprToOpen e))
      (openAtDepth cb (P.map Prod.fst) (dexprToOpen out))

-- Bidirectional `ExposeStepCanon` simulation (7):
-- In `hit`, the left spine head is a `.former` (`hregFormer`) and the right spine head is `.priv`,
-- neither of which is a β/ζ/δ redex; so `s` and `b` share the exact same redex head.
theorem PartialRepl.step_expose_fwd (hnd : (rows₀.map (·.name)).Nodup)
    (hregClosed) (hregFormer) {s b s' : OpenTerm}
    (h : PartialRepl P lsB reg s b) (hstep : ExposeStepCanon rows₀ s s') :
    ∃ b', ExposeStepCanon rows₀ b b' ∧ PartialRepl P lsB reg s' b'

theorem PartialRepl.step_expose_bwd (hnd : (rows₀.map (·.name)).Nodup)
    (hregClosed) (hregFormer) {s b b' : OpenTerm}
    (h : PartialRepl P lsB reg s b) (hstep : ExposeStepCanon rows₀ b b') :
    ∃ s', ExposeStepCanon rows₀ s s' ∧ PartialRepl P lsB reg s' b'

-- Bidirectional `UnannotatesT` simulation (8):
-- Every gadget in `unary ∪ binary` is a `.definition` row (`GadgetsOK`), never a `.former` or `.priv`.
theorem PartialRepl.unannotates_fwd (hnd : (rows₀.map (·.name)).Nodup)
    (hregFormer) {unary binary : List Name} (hg : GadgetsOK rows₀ unary binary)
    {s b s' : OpenTerm} (h : PartialRepl P lsB reg s b) (hu : UnannotatesT unary binary s s') :
    ∃ b', UnannotatesT unary binary b b' ∧ PartialRepl P lsB reg s' b'

theorem PartialRepl.unannotates_bwd (hnd : (rows₀.map (·.name)).Nodup)
    (hregFormer) {unary binary : List Name} (hg : GadgetsOK rows₀ unary binary)
    {s b b' : OpenTerm} (h : PartialRepl P lsB reg s b) (hu : UnannotatesT unary binary b b') :
    ∃ s', UnannotatesT unary binary s s' ∧ PartialRepl P lsB reg s' b'

-- No-`.priv` collapse (9) and free-variable preservation (10):
theorem PartialRepl.eq_of_no_priv {s b : OpenTerm} (h : PartialRepl P lsB reg s b)
    (hno : OpenTerm.mentions (List.ofFn fun a : Fin reg.length => SessionHead.priv a.val) b = false) :
    s = b

theorem PartialRepl.scoped (hregClosed) {xs : List Nat} {s b : OpenTerm}
    (h : PartialRepl P lsB reg s b) (hs : ScopedT xs s) (hP : ∀ p ∈ P, p.1 ∈ xs) :
    ScopedT xs b
```

*Proof notes:*
- `(6)`: induction on `ReplaceBodyAt` (`SessionTheory/DiscoverRun.lean:267-305`). At `existing`/`allocate`, `hcat` identifies `hd = .name ci.occ` and `entries[ci.sortIdx].key.containerOcc = ci.occ` (from `ContainerCatalogueT`, `Layout.lean:105-108`, and `syn.containerFn`, `Layout.lean:22`); `openAtDepth_abstractParam` (generalized to arbitrary `inner : Nat`) turns `(args.take ci.nparams).mapM (DExpr.abstractParam np cb 0) = some absDs` into `openAtDepth cb (P.map Prod.fst) (dexprToOpen (args.take ci.nparams)) = absDs.map (dexprOpenAt P)`, and `args.drop ci.nparams` matches by `PartialRepl.refl`.
- `(7)` & `(8)`: `hit` cannot fire at a redex or gadget head because `rows₀` has unique names and `.former ≠ .definition`, while `.priv` is never `.lam`/`.letE`/`.name`. In δ, the definition body `v.toOpen.substLevels r.params us` is identical on both sides (`PartialRepl.refl`).
- `(9)`: structural induction on `PartialRepl`; `hit` is contradicted because `b` mentions `.priv a.val`.
- `(10)`: structural induction on `PartialRepl`; `hit` introduces only `OpenTermH.vars P` (in `xs` by `hP`) and `rest_b` (in `xs` by IH on `rest_s`).

## 3. Existential reading and conversion lemma in `defAuxEnv`

Working in `defAuxEnv` ([exposure.md](exposure.md) §3) avoids the opaque-axiom typing hurdle of `expEnv`: inside `defAuxEnv`, `.const (defAuxHead a) Level.param` applied to `P_vars` δβ-reduces directly to `indHeadSpec e_a.η e_a.sort e_a.us` applied to `e_a.d` (using `replaceBody_hit_restore_defeq`, `Model/Inductive/ReplaceTheory.lean:1165`). Therefore a typed reading of `s` in `defAuxEnv` produces a genuinely typed, `Defeq`-equal reading of `b'` in the **same** context `Ξ`:

```lean
theorem PartialRepl.reads_exists {P : Pred} {b : BlockDecl} {syn : BlockSyn b}
    {bev : BlockEv P b syn} {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    {s b' : OpenTerm} (hpr : PartialRepl syn.P (syn.universes.map .param) syn.registry s b')
    {n m : Nat} {Ξ : LocalTele (defAuxSigs P b syn) syn.universes.length n m}
    {φ : Nat → Option (Var n)} {e_s : Expr (defAuxSigs P b syn) syn.universes.length n}
    {T : Expr (defAuxSigs P b syn) syn.universes.length m}
    (hΓ : (defAuxEnv P b syn bev)[Ξ.toCtx] ⊢ ok)
    (hnp_n : bev.fe.np ≤ n) (hnp_m : bev.fe.np ≤ m)
    (hP_map : ∀ q : Fin bev.fe.np, φ (syn.P[q.val]'(by omega)).1 = some ⟨q.val, by omega⟩)
    (hparamVar : ∀ q : Fin bev.fe.np, Ξ.letSubst ⟨q.val, by omega⟩ = .var ⟨q.val, by omega⟩)
    (hparamWF : (defAuxEnv P b syn bev)[Ξ.toCtx] ⊢
      (fun q : Fin bev.fe.np => .var ⟨q.val, by omega⟩) ⊣
      (bev.fe.paramsUp b.types.length).map (pubToDefAux P b syn bev).sigs)
    (hrd : Reads (defAuxEnv P b syn bev) .all (defAuxRoles P b syn bev)
      syn.universes bev.universes_nodup Ξ φ (s.close bev.priv) e_s)
    (hty : (defAuxEnv P b syn bev)[Ξ.toCtx] ⊢ e_s.subst Ξ.letSubst : T) :
    ∃ e_b : Expr (defAuxSigs P b syn) syn.universes.length n,
      Reads (defAuxEnv P b syn bev) .all (defAuxRoles P b syn bev)
        syn.universes bev.universes_nodup Ξ φ (b'.close bev.priv) e_b ∧
      ((defAuxEnv P b syn bev)[Ξ.toCtx] ⊢ e_s.subst Ξ.letSubst ≡ e_b.subst Ξ.letSubst : T)
```

*Proof outline:* induction on `hpr` generalizing `n, m, Ξ, φ, e_s, T`:
- Leaves (`bound`, `free`, `sort`, `const`, `natLit`, `strLit`): take `e_b := e_s`, `Defeq.refl`.
- `app`, `lam`, `pi`, `letE`, `proj`: invert `hrd` and `hty` (`HasType.*_inv`), apply IH to subterms, transport inner binder readings across `CtxEquiv` via `reads_ctxEquiv` ([exposure.md](exposure.md) §2), and rebuild via `Reads.*` and `Defeq.*` congruence.
- `hit {a, rest_s, rest_b}`: invert `hrd` and `hty` along `apps (ps_a ++ rest_s)`; `Defeq.delta` on `defAuxHead a` + β-reduction of `restoreTerm … (Fin.natAdd p a)` + `replaceBody_hit_restore_defeq` (`ReplaceTheory.lean:1165`) equates `(.const (defAuxHead a) Level.param).wkClosed.apps P_vars` with the reading of `(.const (.name key.containerOcc) us_a).apps ps_a` in `defAuxEnv[Ξ.toCtx]`; then apply the `app` step along `List.Forall₂ PartialRepl rest_s rest_b`.

## 4. Application to an installed nested container's own public vs expanded walk

When a container `K` itself has `K.nnested > 0`, its installing step (`Installed P e.η`, [provenance.md](provenance.md)) runs `FieldWalkAtT` on `syn_K.expandedRoot` (from `syn_K.outss`), whereas `I` specializes `K`'s public constructor row `rc.type` (from `syn_K.seeds`). `PartialRepl.of_replaceBodyAt` relates `rc.type` to `syn_K.expandedRoot` under `K`'s own `(syn_K.P, kLevels, syn_K.registry)`. By `PartialRepl.step_expose_bwd`, `PartialRepl.unannotates_bwd`, and `PartialRepl.eq_of_no_priv`:
1. For any `.ordinary` exit of `K` at `(args_K, tail_K)`, `K`'s public field walks by the exact same canonical steps to `(args_K_pub, tail_K)` (identical clean exit `tail_K`, `PartialRepl`-related domains unannotated to identical `args_K`).
2. For any `.recursive (.inl s') idx_K` exit of `K`, `K`'s public field walks to `(args_K_pub, (.const (.name all_K[s']) kLevels).apps (vars P_K ++ idx_K))`.
3. For any `.recursive (.inr a₁) idx_K` exit of `K`, `PartialRepl.hit` at the exit yields `tail_K_pub = (.const (.name kReg[a₁].key.containerOcc) (kReg[a₁].key.rawLevels.map ofRaw)).apps (ps_K_a₁ ++ idx_K)` with identical clean `args_K` and `idx_K`.

This gives [ctor-valid.md](ctor-valid.md) a uniform public walk on `rc.type` for both `K.nnested = 0` and `K.nnested > 0`.
