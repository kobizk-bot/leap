# Milestone 1c, nested support: uniform auxiliary parameters (M-A and N2)

Part of [section 5 of the milestone 1c plan](../stateful-layer-m1c.md). The proof is in `theory/Model/Inductive/Uniform.lean`. The excerpts below describe its construction. Lean is cited on `origin/model-m1c` at `147c5d8b94` (`kernel/verification/metalean/` and `kernel/verification/refinement/theory/`).

## 1. Why `Expr.SelfUniform` alone is too strict

In `Metalean/Typing/NestedSupported.lean:749, 1078`, the syntactic condition considered here would require `((I.auxSorts a).params q).SelfUniform le_rfl`. This fails for `blockOf P b syn bev` for two independent reasons:

1. **`primTerm` λ-wrapper:** `auxParams` (`Model/Inductive/Block.lean`) maps each primary family axiom `famAxHead (.inl s)` to `primTerm s = λ (p₀ … p_{np-1}) (i₀ … i_{ni-1}), .ind .here s Level.param (var p) (var i)`. Under `wkClosed`, its parameter variable `var q` sits inside the λ-wrapper rather than at the outer parameter slot `0..np-1`, failing `Expr.SelfUniform` whenever `b.params ≥ 1` (e.g. `inductive Tree (α : Type) | node : List (Tree α) → Tree α`).
2. **Primitive projections (`.proj`):** `Term.UniformOccs.proj` (`Model/Inductive/Layout.lean:219`) allows `.proj o i s` for any predecessor structure `o ∉ primaryNames` with `s.UniformOccs`. `Reads.proj` (`Model/Reads.lean:183-196`) compiles `.proj o i s` into `canonicalProjTerm … ps_raw … s'`, where `ps_raw` is an existentially chosen `Expr` witnessing `s' : .ind (.there η₀) sSort ls ps_raw hi.elim`. Even when `s'` is `SelfUniform`, `ps_raw` is not guaranteed syntactically `SelfUniform` (and producing a `SelfUniform` `ps_raw'` syntactically would require WHNF preservation of `SelfUniform` in `E₀.snoc (.inductive I)`).

Both blockers vanish when `primAuxParamsUniform` is relaxed to the syntactic inductive `Expr.SelfUniformNoRec` below, which captures exactly what `midAtoms_auxParams_eq` (`Metalean/SetSemantics/Consistency/NestedModel.lean:432-444`) needs: equality of denotation between `midAtoms` and `candAtoms` at `(ls, vps)`.

## 2. M-A: `Expr.SelfUniformNoRec` in `Metalean/Typing/NestedSupported.lean`

Add `Expr.SelfUniformNoRec` right after `Expr.SelfUniform` (`NestedSupported.lean:117-165`), using only `Metalean.Syntax.Inductive.Basic` and `DefeqNoRec` (no `SetSemantics` or `Projection.lean` imports):

```lean
/-- `Expr.SelfUniformNoRec E₀ I hn Γ e`: `e` in scope `n ≥ ι.nparams` over `Γ` is semantically
invariant between `midAtoms` and `candAtoms` at fixed `(ls, vps)` — closed under:
1. any syntactically `Expr.SelfUniform` expression (including all `.ind .here` with uniform
   levels/params and all predecessor constants/inductives),
2. `DefeqNoRec` conversion in `E₀.snoc (.inductive I)` over `Γ`,
3. structural term constructors (`app`, `lam`, `forallE`, `letE`, predecessor `.ind`/`.ctor`/`.recr`/`.quot*`),
4. 1-constructor, 0-index predecessor structure projections (`.recr (.there η₀)` whose unique
   constructor minor returns a single field variable `caseOrdinary f` or `caseRecursive r`,
   requiring `SelfUniformNoRec` on the major premise `maj` only — NOT on `ps`, `ms`, or `mins`). -/
inductive Expr.SelfUniformNoRec {ζ₀ : Sigs} {ι : IndSig} (E₀ : Env ζ₀) (I : Inductive ζ₀ ι) :
    {n : Nat} → (hn : ι.nparams ≤ n) →
    Ctx (ζ₀.snoc (.inductive ι)) ι.nlevels 0 n →
    Expr (ζ₀.snoc (.inductive ι)) ι.nlevels n → Prop where
  | of_selfUniform {n : Nat} {hn : ι.nparams ≤ n}
      {Γ : Ctx (ζ₀.snoc (.inductive ι)) ι.nlevels 0 n}
      {e : Expr (ζ₀.snoc (.inductive ι)) ι.nlevels n} :
      e.SelfUniform hn → Expr.SelfUniformNoRec E₀ I hn Γ e
  | defeq {n : Nat} {hn : ι.nparams ≤ n}
      {Γ : Ctx (ζ₀.snoc (.inductive ι)) ι.nlevels 0 n}
      {e₁ e₂ T : Expr (ζ₀.snoc (.inductive ι)) ι.nlevels n} :
      DefeqNoRec E₀ I Γ e₁ e₂ T →
      Expr.SelfUniformNoRec E₀ I hn Γ e₂ →
      Expr.SelfUniformNoRec E₀ I hn Γ e₁
  | app {n : Nat} {hn : ι.nparams ≤ n} {Γ f a} :
      Expr.SelfUniformNoRec E₀ I hn Γ f →
      Expr.SelfUniformNoRec E₀ I hn Γ a →
      Expr.SelfUniformNoRec E₀ I hn Γ (.app f a)
  | lam {n : Nat} {hn : ι.nparams ≤ n} {Γ t b} :
      Expr.SelfUniformNoRec E₀ I hn Γ t →
      Expr.SelfUniformNoRec E₀ I (Nat.le_succ_of_le hn) (Γ.snoc t) b →
      Expr.SelfUniformNoRec E₀ I hn Γ (.lam t b)
  | forallE {n : Nat} {hn : ι.nparams ≤ n} {Γ t b} :
      Expr.SelfUniformNoRec E₀ I hn Γ t →
      Expr.SelfUniformNoRec E₀ I (Nat.le_succ_of_le hn) (Γ.snoc t) b →
      Expr.SelfUniformNoRec E₀ I hn Γ (.forallE t b)
  | letE {n : Nat} {hn : ι.nparams ≤ n} {Γ t v b} :
      Expr.SelfUniformNoRec E₀ I hn Γ (b.inst v) →
      Expr.SelfUniformNoRec E₀ I hn Γ (.letE t v b)
  | ind_here {n : Nat} {hn : ι.nparams ≤ n} {Γ} (s : Fin ι.nsorts)
      (is : Fin (ι.nindices s) → Expr (ζ₀.snoc (.inductive ι)) ι.nlevels n) :
      (∀ i, Expr.SelfUniformNoRec E₀ I hn Γ (is i)) →
      Expr.SelfUniformNoRec E₀ I hn Γ
        (.ind .here s Level.param (fun p => .var ⟨p.val, by omega⟩) is)
  | ind_there {n : Nat} {hn : ι.nparams ≤ n} {Γ} {ι₀ : IndSig}
      (η₀ : Head ζ₀ (.inductive ι₀)) (s : Fin ι₀.nsorts)
      (ls : Fin ι₀.nlevels → Level ι.nlevels)
      (ps : Fin ι₀.nparams → Expr (ζ₀.snoc (.inductive ι)) ι.nlevels n)
      (is : Fin (ι₀.nindices s) → Expr (ζ₀.snoc (.inductive ι)) ι.nlevels n) :
      (∀ p, Expr.SelfUniformNoRec E₀ I hn Γ (ps p)) →
      (∀ i, Expr.SelfUniformNoRec E₀ I hn Γ (is i)) →
      Expr.SelfUniformNoRec E₀ I hn Γ (.ind (.there η₀) s ls ps is)
  | ctor_there {n : Nat} {hn : ι.nparams ≤ n} {Γ} {ι₀ : IndSig}
      (η₀ : Head ζ₀ (.inductive ι₀)) (s : Fin ι₀.nsorts) (c : Fin (ι₀.nctors s))
      (ls : Fin ι₀.nlevels → Level ι.nlevels) (ps fds rfs) :
      (∀ p, Expr.SelfUniformNoRec E₀ I hn Γ (ps p)) →
      (∀ f, Expr.SelfUniformNoRec E₀ I hn Γ (fds f)) →
      (∀ r, Expr.SelfUniformNoRec E₀ I hn Γ (rfs r)) →
      Expr.SelfUniformNoRec E₀ I hn Γ (.ctor (.there η₀) s c ls ps fds rfs)
  | recr_there {n : Nat} {hn : ι.nparams ≤ n} {Γ} {ι₀ : IndSig}
      (η₀ : Head ζ₀ (.inductive ι₀)) (s : ι₀.SortIdx)
      (ls : Fin ι₀.nlevels → Level ι.nlevels) (v : Level ι.nlevels) (ps ms mins is maj) :
      (∀ p, Expr.SelfUniformNoRec E₀ I hn Γ (ps p)) →
      (∀ t, Expr.SelfUniformNoRec E₀ I hn Γ (ms t)) →
      (∀ t c, Expr.SelfUniformNoRec E₀ I hn Γ (mins t c)) →
      (∀ i, Expr.SelfUniformNoRec E₀ I hn Γ (is i)) →
      Expr.SelfUniformNoRec E₀ I hn Γ maj →
      Expr.SelfUniformNoRec E₀ I hn Γ (.recr (.there η₀) s ls v ps ms mins is maj)
  | quot_there {n : Nat} {hn : ι.nparams ≤ n} {Γ} (η₀ : Head ζ₀ .quot) (l α r) :
      Expr.SelfUniformNoRec E₀ I hn Γ α →
      Expr.SelfUniformNoRec E₀ I hn Γ r →
      Expr.SelfUniformNoRec E₀ I hn Γ (.quot (.there η₀) l α r)
  | quotMk_there {n : Nat} {hn : ι.nparams ≤ n} {Γ} (η₀ : Head ζ₀ .quot) (l α r a) :
      Expr.SelfUniformNoRec E₀ I hn Γ α →
      Expr.SelfUniformNoRec E₀ I hn Γ r →
      Expr.SelfUniformNoRec E₀ I hn Γ a →
      Expr.SelfUniformNoRec E₀ I hn Γ (.quotMk (.there η₀) l α r a)
  | quotLift_there {n : Nat} {hn : ι.nparams ≤ n} {Γ} (η₀ : Head ζ₀ .quot) (l₁ l₂ α r β f h a) :
      Expr.SelfUniformNoRec E₀ I hn Γ α →
      Expr.SelfUniformNoRec E₀ I hn Γ r →
      Expr.SelfUniformNoRec E₀ I hn Γ β →
      Expr.SelfUniformNoRec E₀ I hn Γ f →
      Expr.SelfUniformNoRec E₀ I hn Γ h →
      Expr.SelfUniformNoRec E₀ I hn Γ a →
      Expr.SelfUniformNoRec E₀ I hn Γ (.quotLift (.there η₀) l₁ l₂ α r β f h a)
  | quotInd_there {n : Nat} {hn : ι.nparams ≤ n} {Γ} (η₀ : Head ζ₀ .quot) (l α r β f a) :
      Expr.SelfUniformNoRec E₀ I hn Γ α →
      Expr.SelfUniformNoRec E₀ I hn Γ r →
      Expr.SelfUniformNoRec E₀ I hn Γ β →
      Expr.SelfUniformNoRec E₀ I hn Γ f →
      Expr.SelfUniformNoRec E₀ I hn Γ a →
      Expr.SelfUniformNoRec E₀ I hn Γ (.quotInd (.there η₀) l α r β f a)
  /-- 1-constructor, 0-index predecessor structure projection (`canonicalProjTerm`-shape):
  only `maj` needs `SelfUniformNoRec`; `ps`, `ms`, `mins` are unconstrained apart from typing
  and the unique constructor branch returning a single field variable. -/
  | proj_there {n : Nat} {hn : ι.nparams ≤ n} {Γ} {ι₀ : IndSig}
      (η₀ : Head ζ₀ (.inductive ι₀)) (s₀ : Fin ι₀.nsorts) (c₀ : Fin (ι₀.nctors s₀))
      (hc₀ : ∀ c' : Fin (ι₀.nctors s₀), c' = c₀)
      (hi : IsEmpty (Fin (ι₀.nindices s₀)))
      (ls₀ : Fin ι₀.nlevels → Level ι.nlevels) (v : Level ι.nlevels)
      (ps ms mins maj T : _)
      (fieldIdx : Fin (ι₀.ctors s₀ c₀).nfields ⊕ Fin (ι₀.ctors s₀ c₀).nrecFields) :
      (∀ ν, v.eval ν = 0 ∨ ((E₀.get η₀).block.level{ls₀}).eval ν ≠ 0) →
      DefeqNoRec E₀ I Γ maj maj (.ind (.there η₀) s₀ ls₀ ps hi.elim) →
      DefeqNoRec E₀ I Γ (.recr (.there η₀) (.inl s₀) ls₀ v ps ms mins hi.elim maj)
        (.recr (.there η₀) (.inl s₀) ls₀ v ps ms mins hi.elim maj) T →
      DefeqNoRec E₀ I Γ T T (.sort v) →
      mins (.inl s₀) c₀ =
        Ctx.lam
          (match fieldIdx with
           | .inl f => (ι₀.ctors s₀ c₀).caseOrdinary f
           | .inr r => (ι₀.ctors s₀ c₀).caseRecursive r)
          (((E₀.snoc (.inductive I)).get (.there η₀)).block.caseTele (.there η₀) ls₀ ps ms s₀ c₀) →
      Expr.SelfUniformNoRec E₀ I hn Γ maj →
      Expr.SelfUniformNoRec E₀ I hn Γ (.recr (.there η₀) (.inl s₀) ls₀ v ps ms mins hi.elim maj)
```

Replace `primAuxParamsUniform` in `Inductive.NestedSupported` (`NestedSupported.lean:749-751`) and `Inductive.NestedSupported₀` (`NestedSupported.lean:1078-1080`) with:

```lean
  primAuxParamsUniform : ∀ s c r (a : Fin ι.nnested),
    (ι.ctors s c).recursiveTarget r = .inr a →
    ∀ q, ((I.auxSorts a).params q).SelfUniformNoRec E₀ I le_rfl (I.params.map (.step .refl))
```

*(Existing `ConcreteWitnesses.lean` witnesses pass via `Expr.SelfUniformNoRec.of_selfUniform`. We also record the standard 10-line weakening lemma `Expr.SelfUniformNoRec.wk : e.SelfUniformNoRec E₀ I hn Γ → e.wk.SelfUniformNoRec E₀ I (Nat.le_succ_of_le hn) (Γ.snoc A)`, proved by structural induction using `DefeqR.wk` and `Expr.SelfUniform.wk`.)*

## 3. Verification in `Metalean/SetSemantics/Consistency/NestedModel.lean`

`primAuxParamsUniform` has a single consumer in all of `Metalean/`: `midAtoms_auxParams_eq` (`NestedModel.lean:432-444`, called at `:538, :585, :615`). Both `midAtoms_hself` (`NestedModel.lean:404`) and `candAtoms_hself` (`NestedInductive.lean:797`) already exist, so `soundness_noRec` applies to both `midAtoms` and `candAtoms`.

Prove the generalized lemma by induction on `hsu : e.SelfUniformNoRec E₀ I hn Γ`:

```lean
theorem midAtoms_denote_eq_of_selfUniformNoRec
    {ls : Fin ι.nlevels → Level 0} (hpos : I.level{ls}.eval ![] ≠ 0)
    {vps : Slots.{u} ι.nparams} (hvps : m.atoms[![]] ⊨ vps : I.params{ls})
    {n : Nat} {hn : ι.nparams ≤ n}
    {Γ : Ctx (ζ₀.snoc (.inductive ι)) ι.nlevels 0 n}
    {e : Expr (ζ₀.snoc (.inductive ι)) ι.nlevels n}
    (hsu : e.SelfUniformNoRec E₀ I hn Γ)
    {γ : Slots.{u} n}
    (hγ_p : ∀ p : Fin ι.nparams, γ ⟨p.val, by omega⟩ = vps p)
    (hγ_mid : (midAtoms m hE₀ hB S hvalid …)[![]] ⊨ γ : Γ{ls})
    (hγ_cand : (candAtoms m ls vps (levelOf I ls) (fixTableAt m hE₀ hB S hvalid ls vps))[![]] ⊨ γ : Γ{ls}) :
    (midAtoms m hE₀ hB S hvalid …)[γ]⟦e{ls}⟧ =
      (candAtoms m ls vps (levelOf I ls) (fixTableAt m hE₀ hB S hvalid ls vps))[γ]⟦e{ls}⟧
```

**Proof by induction on `hsu`:**
- `of_selfUniform`: `Expr.denote_eq_of_selfUniform (midAtoms_map …) (candAtoms_map …) (midAtoms_ind_eq_candAtoms …) h hγ_p`.
- `defeq hdef _ ih`: `soundness_noRec` on `midAtoms` (via `midAtoms_map` + `midAtoms_hself`) and `candAtoms` (via `candAtoms_map` + `candAtoms_hself`) on `hdef.instLevel ls` equates `e₁` with `e₂` in both models; `ih` equates `e₂` across models.
- `app`, `lam`, `forallE`, `ind_here`, `ind_there`, `ctor_there`, `recr_there`, `quot*_there`: structural congruence (using `midAtoms_ind_eq_candAtoms` for `ind_here`, `midAtoms_map`/`candAtoms_map` for all `.there` atoms, and extending `γ` by `Fin.snoc γ x` with `x ∈ midAtoms[γ]⟦t{ls}⟧ = candAtoms[γ]⟦t{ls}⟧` for `lam`/`forallE`).
- `letE _ ih`: in both models, `ε[γ]⟦(.letE t v b){ls}⟧ = ε[Fin.snoc γ (ε[γ]⟦v{ls}⟧)]⟦b{ls}⟧ = ε[γ]⟦(b.inst v){ls}⟧` by `Expr.denote_subst` (`Metalean/SetSemantics/Denote.lean`), so `ih` closes the case with no typing premise on `v` or `t`.
- **`proj_there` (the new rule):**
  Let `ε₁ := midAtoms …`, `ε₂ := candAtoms …`. By IH, `v_maj := ε₁[γ]⟦maj{ls}⟧ = ε₂[γ]⟦maj{ls}⟧`.
  Case split on `v{ls}.eval ![] = 0`:
  - **If `v{ls}.eval ![] = 0`:** by `soundness_noRec` on `e : T` and `T : .sort v` in `ε₁` and `ε₂`, both `ε₁[γ]⟦e{ls}⟧` and `ε₂[γ]⟦e{ls}⟧` belong to sets in `S_ 0` (`= {∅, {∅}}`), hence both equal `∅`.
  - **If `v{ls}.eval ![] ≠ 0`:** by the hypothesis `∀ ν, v.eval ν = 0 ∨ ((E₀.get η₀).block.level{ls₀}).eval ν ≠ 0`, we have `((E₀.get η₀).block.level{ls₀{ls}}).eval ![] ≠ 0`.
    1. By `soundness_noRec` on `maj : .ind (.there η₀) s₀ ls₀ ps hi.elim` in `ε₁`, `v_maj ∈ ε₁[γ]⟦.ind (.there η₀) s₀ ls₀{ls} (ps{ls}) ![]⟧ = m.atoms (.ind η₀ s₀ ls₀{ls} vps₁ ![])`, and `m.atoms[![]] ⊨ vps₁ : (E₀.get η₀).block.params{ls₀{ls}}`.
    2. By `m.indSound η₀ (ls₀{ls}) |>.posDecode` (`Metalean/SetSemantics/Consistency/Environment.lean:51-62`) and `hc₀`, there exist `vfds₁, vrecFds₁` (well-typed at `vps₁`) with `v_maj = entryValue (tagOf s₀ c₀) (packFin vfds₁ (tuple vrecFds₁))` and `m.atoms (.ctor η₀ s₀ c₀ (ls₀{ls}) vps₁ vfds₁ vrecFds₁) = v_maj` (`ctorPack`, `Consistency/Environment.lean:42-50`).
    3. Applying the exact same two steps in `ε₂` yields `vfds₂, vrecFds₂` with `v_maj = entryValue (tagOf s₀ c₀) (packFin vfds₂ (tuple vrecFds₂))`.
    4. By injectivity of `entryValue`, `packFin`, and `tuple`, **`vfds₁ = vfds₂` and `vrecFds₁ = vrecFds₂`**.
    5. By `m.indSound η₀ (ls₀{ls}) |>.rules.iota` (transported via `midAtoms_map` / `candAtoms_map`), both `ε₁[γ]⟦e{ls}⟧` and `ε₂[γ]⟦e{ls}⟧` evaluate the unique minor `mins (.inl s₀) c₀ = Ctx.lam (projCaseVar s₀ c₀ fieldIdx) (caseTele …)` on `(vfds₁, vrecFds₁, ihs₁)` and `(vfds₂, vrecFds₂, ihs₂)` respectively, yielding `vfds₁ f = vfds₂ f` (when `fieldIdx = .inl f`) or `vrecFds₁ r = vrecFds₂ r` (when `fieldIdx = .inr r`) — completely independent of `ps`, `ms`, and `ihs`.

Then `midAtoms_auxParams_eq` (`NestedModel.lean:432`) is a one-line instantiation at `Γ := I.params.map (.step .refl)`, `γ := vps` (with `hγ_mid` and `hγ_cand` already from `hvps` via `AtomsMap` transport). `midAtoms_recField_eq_candAtoms` (`:460-470`) updates its `hunif` parameter type only.

## 4. N2: Discharging `primAuxParamsUniform` for `blockOf`

```lean
/-- Every auxiliary parameter tree targeted by a primary recursive field satisfies
`Term.UniformOccs` (`Layout.lean:205-227`). -/
theorem prim_aux_params_uniformOccs {P : Pred} {b : BlockDecl} {syn : BlockSyn b}
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    {s : Fin b.types.length} {c : Fin (b.types[s]).ctors.length}
    {g : Fin (syn.fields (Fin.castAdd syn.registry.length s) (c.cast …)).length}
    {a : Fin syn.registry.length} {idx : List OpenTerm}
    (hex : syn.exits (Fin.castAdd syn.registry.length s) (c.cast …) g = .recursive (.inr a) idx)
    (q : Fin (syn.registry[a]).key.abstractedParams.length) :
    ∃ t_q : Term,
      OpenTerm.toClosedDExpr t_q.toOpen = some ((syn.registry[a]).key.abstractedParams[q.val]) ∧
      t_q.UniformOccs (b.types.map (·.sig.name)) syn.universes b.params 0

/-- Any `Term.UniformOccs` tree read in `bev.fe.pubEnv` under an arbitrary `LocalTele` `Ξ`
(whose `let`-substituted bindings are `SelfUniformNoRec` and whose first `np` slots are the
block parameter variables) maps under `primMap ∘ subst Ξ.letSubst` to `Expr.SelfUniformNoRec`
in `P.E.snoc (.inductive (blockOf P b syn bev))`. -/
theorem uniformOccs_primMap_selfUniformNoRec
    {P : Pred} {b : BlockDecl} {syn : BlockSyn b} {bev : BlockEv P b syn}
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    {d m : Nat}
    {Ξ : LocalTele (famAxSigs P.ζ syn.universes.length b.types.length)
      syn.universes.length (bev.fe.np + d) (bev.fe.np + m)}
    {t : Term} {e_pub : Expr (famAxSigs P.ζ syn.universes.length b.types.length)
      syn.universes.length (bev.fe.np + d)}
    {T_pub : Expr (famAxSigs P.ζ syn.universes.length b.types.length)
      syn.universes.length (bev.fe.np + m)}
    (hu : t.UniformOccs (b.types.map (·.sig.name)) syn.universes b.params d)
    (hΓ : bev.fe.pubEnv[Ξ.toCtx] ⊢ ok)
    (hP_let : ∀ q : Fin bev.fe.np, Ξ.letSubst ⟨q.val, by omega⟩ = .var ⟨q.val, by omega⟩)
    (hletUnif : ∀ v : Var (bev.fe.np + d),
      (primMap P b syn bev (Ξ.letSubst v)).SelfUniformNoRec P.E (blockOf P b syn bev)
        (by dsimp [blockSig]; omega)
        (primMapCtx P b syn bev Ξ.toCtx))
    (hrd : Reads bev.fe.pubEnv .all (pubAxRoles P bev.fe bev.primNames_nodup bev.names_fresh)
      syn.universes bev.universes_nodup Ξ (fun _ => none) t e_pub)
    (hty : bev.fe.pubEnv[Ξ.toCtx] ⊢ e_pub.subst Ξ.letSubst : T_pub) :
    (primMap P b syn bev (e_pub.subst Ξ.letSubst)).SelfUniformNoRec P.E (blockOf P b syn bev)
      (by dsimp [blockSig]; omega)
      (primMapCtx P b syn bev Ξ.toCtx)

/-- **N2:** `primAuxParamsUniform` for `I := blockOf P b syn bev`. -/
theorem blockOf_primAuxParamsUniform
    {P : Pred} {b : BlockDecl} {syn : BlockSyn b} {bev : BlockEv P b syn}
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs) :
    let I := blockOf P b syn bev
    let ι := blockSig P b syn bev
    ∀ (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (r : Fin (ι.ctors s c).nrecFields)
      (a : Fin ι.nnested),
      (ι.ctors s c).recursiveTarget r = .inr a →
      ∀ q : Fin (I.auxSorts a).containerSig.nparams,
        ((I.auxSorts a).params q).SelfUniformNoRec P.E I le_rfl (I.params.map (.step .refl))
```

*Proof notes:*
- `prim_aux_params_uniformOccs`: `hex` forces `.priv a` to occur in `syn.outss[s][c]` (`ExposeStepT` never introduces `.priv a`); `ReplaceBodyAt` on `syn.seeds[s][c]` produces `.priv a` only via `existing` or `allocate` at a `ContainerHit` subterm whose `args.take ci.nparams` abstract via `DExpr.abstractParam b.params cb 0` to `syn.registry[a].key.abstractedParams`. By `UniformOccsOK` (`Layout.lean:226`), `syn.seeds[s][c]` satisfies `Term.UniformOccs … 0`, every subterm at depth `cb` satisfies `Term.UniformOccs … cb`, and `abstractParam` shifts `cb` back to `0`.
- `uniformOccs_primMap_selfUniformNoRec`: induction on `hu` generalizing `m, Ξ, e_pub, T_pub`, inverting `hrd` and `hty`:
  - `occ`: `e_pub.subst Ξ.letSubst = (.const (famAxHead (.inl s')) Level.param).wkClosed.apps (fun q => .var ⟨q.val, _⟩)` (by `hP_let`); `primMap` gives `(primTerm s').wkClosed.apps paramVars`, which by `famIndTerm_apps_defeqNoRec` (`StageMaps.lean`) is `DefeqNoRec`-equal in `primMapCtx Ξ.toCtx` to `Ctx.lam (.ind .here s' Level.param (fun p => .var ⟨p.val, _⟩) (fun i => .var ⟨n + i.val, _⟩)) (((I.indices s').map (.step .refl)).wkN m)`, which is `SelfUniformNoRec.of_selfUniform` (even when `ι.nindices s' > 0`, because `I.indices s'` lives in `P.E` with zero `.here`!). Then `SelfUniformNoRec.defeq` closes the case.
  - `bound`: `e_pub = .var v`, so `primMap (e_pub.subst Ξ.letSubst) = primMap (Ξ.letSubst v)`, closed immediately by `hletUnif v`.
  - `const` (`n ∉ primaryNames`), `free`, `sort`: `primMap` maps predecessor heads to `.there _` with no `.here`, hence `of_selfUniform`.
  - `natLit`, `strLit`: the reading is `(ρ.litN k).wkClosed` or `(ρ.litS s).wkClosed`, built from the heads of names in `natLiteralNames` or `stringLiteralNames` (`Model/Reads.lean:66-97`); by the rule's premise ([layout.md](layout.md) §3) none is a primary, so in `pubAxRoles` each is a predecessor head and the case is `of_selfUniform`.
  - `app`: `Defeq.app_inv` + IH + `SelfUniformNoRec.app`.
  - `lam`, `pi`: `Defeq.lam_inv` / `Defeq.forallE_ty_inv`; extend `Ξ` to `Ξ.snocVar d'` (lifting `hletUnif` via `SelfUniformNoRec.wk` and `of_selfUniform` for the new variable); IH + `SelfUniformNoRec.lam` / `.forallE`.
  - `letE`: `Defeq.letE_inv` (`Inversion.lean:852-859`) gives `bev.fe.pubEnv[Ξ.toCtx] ⊢ v'.subst Ξ.letSubst : ty'.subst Ξ.letSubst` and `bev.fe.pubEnv[Ξ.toCtx] ⊢ (b'.subst Ξ.letSubst.lift).inst (v'.subst Ξ.letSubst) : r`, which is `b'.subst (Ξ.snocLet ty' v').letSubst : r` over the same `toCtx`. IH on `v` supplies `hletUnif` for the new variable of `Ξ.snocLet ty' v'`, IH on `b` gives `SelfUniformNoRec … (primMap (b'.subst (Ξ.snocLet ty' v').letSubst))`, and `SelfUniformNoRec.letE` (zeta) closes the case directly.
  - `proj` (`o ∉ primaryNames`): `Reads.proj` builds `canonicalProjTerm … ps_raw … s'` with `E[Ξ.toCtx] ⊢ s'.subst Ξ.letSubst : .ind η₀ s₀ ls₀ (fun p => (ps_raw p).subst Ξ.letSubst) hi.elim`. Applying `primMap ∘ subst Ξ.letSubst` yields `.recr (.there η₀) (.inl s₀) ls₀ v (primMap ∘ subst Ξ.letSubst ∘ ps_raw) ms mins hi.elim (primMap (s'.subst Ξ.letSubst))` with `mins (.inl s₀) c₀ = Ctx.lam (projCaseVar …) (caseTele …)` (`Metalean/Checker/Value/Projection.lean:380-401`) and `∀ ν, v.eval ν = 0 ∨ ((P.E.get η₀).block.level{ls₀}).eval ν ≠ 0` (from `TelescopeProjOK`'s `GenericProjOK`). IH on `s'` + `SelfUniformNoRec.proj_there` closes the case directly.
- `blockOf_primAuxParamsUniform`: instantiates `uniformOccs_primMap_selfUniformNoRec` at `Ξ := LocalTele.ofCtx (bev.fe.paramsUp b.types.length)` (where `Ξ.letSubst = Subst.id`, so `hP_let` is `rfl` and `hletUnif` is `of_selfUniform`), combined with `prim_aux_params_uniformOccs`, `EntryReadsT`, `reads_unique_defeq_ctx`, `primMap_defeq`, and `SelfUniformNoRec.defeq`.
