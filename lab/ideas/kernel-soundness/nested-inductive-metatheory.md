# Metatheory of nested inductives

## Goals

5 (formal theory of Lean) and 1 (fast building and checking): a kernel proof that can use unique typing and subject reduction, instead of checks that exist only because those properties are unproved.

## Sketch

This document presents an extension of `metalean`'s core calculus and coherent-shape domain model to **certified, self-free nested inductive blocks**, formalised in [`kernel/verification/metalean/`](../../../kernel/verification/metalean). All source citations are relative to its `Metalean/` directory. An inventory of what remains open beyond Result A is given in §4.1.

The presentation separates two parts:

### Result A (§2.1, proved in §3)

For the extended calculus of §1 governed by the **sufficient** certificate and disciplines `(M1)`–`(M10)` (§1.3), all three metatheoretic theorem groups of `metalean` hold: definitional inversion (`TypeEq.sort_inj`, `TypeEq.forallE_inj`, `Defeq.ind_inj`, `TypeEq.quot_inj`), unique typing (`Defeq.uniqTy`, `TypeEq.sort_uniq`), and weak-head subject reduction (`WHRed.defeq`, `WHRedS.defeq`, `WHRed.klike_all_defeq` / `klike_defeq` / `klike_aux_defeq`, together with `WHRed.structAuxIota_defeq`).

The domain model is extended directly rather than translating nested inductives syntactically into mutual inductives, preserving open-term definitional equality on container types, open-term $\iota$-reduction on public constructors, and structural-container $\eta$-$\iota$ reduction.
### Specification B (§2.2)

A kernel specification stating what a kernel must establish about a nested declaration so that the certificate of Result A exists and its operations match the calculus of §1.

We distinguish per-block declaration checks `(M1)`–`(M8)`, calculus-level disciplines `(M9)`, and the installed-witness representation `(M10)`, audit where Result A uses each item, and catalogue separately the additional checks a kernel may perform that Result A does not use—explaining why Result A goes through without each check and what each check is needed for instead (including an explicit negative-container example showing that omitting positivity breaks logical consistency even while Result A holds).

## Builds on

- [metalean](https://github.com/intgrah/metalean), which proves the three theorem groups for Lean's idealised type theory with mutual inductives and declines nested ones.
- The domain-theoretic method of *Definitional Inversion, Without Normalisation* ([arXiv:2607.13662](https://arxiv.org/abs/2607.13662)), formalised for a small theory in [domain-semantics-lean](https://github.com/digama0/domain-semantics-lean).
- [Lean4Lean](https://arxiv.org/abs/2403.14064), which states unique typing and definitional inversion for Lean as conjectures.
- An earlier kernel correctness attempt that identified subject reduction as the missing metatheoretic input.

## Open questions

§4.1 has the full list. The ones that decide how this connects to the executable kernel and full soundness:

- **Can a kernel establish the certificate?** Specification B (§2.2) says what must be established; `Metatheory/NestedExamples.lean` certifies a suite of hand-written declarations (including nested-of-nested, indexed, structural, inner-binder, and universe-polymorphic containers), leaving the general kernel-to-certificate translation open.
- **Which checks can a kernel drop?** §2.2 lists the checks the three theorems do not use. Positivity and the field universe bounds are among them and are still needed for consistency, so each entry needs its own justification before it is removed.
### Consistency of nested blocks

The three theorem groups of Result A say nothing about logical consistency. `SetSemantics/Consistency/Main.lean` proves set-theoretic consistency separately for well-formed, axiom-free extensions of `ClassicalEnv.E` whose inductive blocks satisfy `Entry.SetSupported`, covering ordinary small blocks (`Inductive.SetSmall`) and genuinely nested blocks (`NestedSupported₀`, covering both positive-level and level-zero/universe-polymorphic valuations). See [nested-inductive-consistency.md](nested-inductive-consistency.md).
---

## 1. The Calculus of Certified Nested Blocks

### 1.1 Signatures, Expressions, `Eq.block`, and Weak-Head Reduction

We extend `Syntax/Sig.lean` with auxiliary constructor signatures and four fields on `IndSig`. Write $M = \iota.\mathrm{nsorts}$, $N = \iota.\mathrm{nnested}$, and $\iota.\mathrm{totalSorts} := M + N$. In the Lean formalisation, the unified sort index type is `IndSig.SortIdx ι := Fin ι.nsorts ⊕ Fin ι.nnested` (`.inl` for primary sorts, `.inr` for auxiliary views), written equivalently below as `Fin ι.totalSorts` with `Fin.castAdd N s₀` / `M + a`.

```lean
structure AuxCtorSig (totalSorts : Nat) where
  ctorNfields : Nat
  ctorNrecFields : Nat
  nIhs : Nat
  ihFieldPos : Fin nIhs → Fin (ctorNfields + ctorNrecFields)
  ihArity : Fin nIhs → Nat
  ihTarget : Fin nIhs → Fin totalSorts
deriving DecidableEq

structure IndSig where
  nlevels : Nat
  nparams : Nat
  nsorts : Nat
  nnested : Nat
  nindices : Fin nsorts → Nat
  nctors : Fin nsorts → Nat
  ctors : (s : Fin nsorts) → Fin (nctors s) → CtorSig (nsorts + nnested)
  auxNindices : Fin nnested → Nat
  auxNctors : Fin nnested → Nat
  auxCtors : (a : Fin nnested) → Fin (auxNctors a) → AuxCtorSig (nsorts + nnested)
deriving DecidableEq
```

Here `CtorSig totalSorts` (`Syntax/Sig.lean`) generalizes `recursiveTarget : Fin nrecFields → Fin totalSorts`, and `ihFieldPos` is a plain function (injectivity is not required). In `Semantics/Basis/Shape.lean`, `CtorHead.sig` updates to `abbrev CtorHead.sig (head : CtorHead ζ) : CtorSig head.ι.totalSorts := head.ι.ctors head.s head.c`.

The types `IndHead`, `CtorHead`, `IndCode`, `QuotCode`, and `Shape` (`Semantics/Basis/Shape.lean`) remain strictly primary (`s : Fin ι.nsorts`, `c : Fin (ι.nctors s)`), adding no new `Shape` constructors.

On `ι : IndSig`, define the unified accessors for `s : Fin ι.totalSorts` by `Fin.addCases`:

- `ι.allNindices : Fin ι.totalSorts → Nat` returns `ι.nindices s₀` on `Fin.castAdd N s₀` and `ι.auxNindices a` on `Fin.natAdd M a`.
- `ι.allNctors : Fin ι.totalSorts → Nat` returns `ι.nctors s₀` on `Fin.castAdd N s₀` and `ι.auxNctors a` on `Fin.natAdd M a`.
- `ι.allCtorNfields s c`, `ι.allCtorNrecFields s c`, and `ι.allCtorArity s c := allCtorNfields s c + allCtorNrecFields s c` dispatch to `(ι.ctors s₀ c).{nfields,nrecFields}` on primary sorts and `(ι.auxCtors a c).{ctorNfields,ctorNrecFields}` on auxiliary sorts.
- `ι.allCtorNIhs s c`, `ι.allCtorIhArity s c f`, and `ι.allCtorIhTarget s c f` dispatch to `(ι.ctors s₀ c).{nrecFields,recursiveArity,recursiveTarget}` on primary sorts and `(ι.auxCtors a c).{nIhs,ihArity,ihTarget}` on auxiliary sorts.
- `ι.allMotivesEnd := ι.nparams + ι.totalSorts`, `ι.allCasesEnd := ι.allMotivesEnd + Fin.sum ι.allNctors`, and `ι.allRecrEnd (s : Fin ι.totalSorts) := ι.allCasesEnd + ι.allNindices s + 1`. `RecrBinder ι s` and `RecrBinder.resolve : RecrBinder ι s → Fin (ι.allRecrEnd s)` (`Syntax/Sig.lean`) generalize verbatim by replacing `nsorts`/`nctors`/`nindices` with `totalSorts`/`allNctors`/`allNindices`, preserving `resolve_surjective`.

In `Syntax/Expr.lean`, `.ind` and `.ctor` remain strictly primary (`s : Fin ι.nsorts`, `c : Fin (ι.nctors s)`). Only `.recr` generalizes to `s : Fin ι.totalSorts`, `ms : Fin ι.totalSorts → Expr ζ ℓ n`, `mins : (t : Fin ι.totalSorts) → Fin (ι.allNctors t) → Expr ζ ℓ n`, and `is : Fin (ι.allNindices s) → Expr ζ ℓ n`.

In `Syntax/Eq.lean`, `Eq.sig` receives `nnested := 0`, `auxNindices := Fin.elim0`, `auxNctors := Fin.elim0`, `auxCtors := Fin.elim0`, and `Eq.block` receives `auxSorts := Fin.elim0`, keeping all quotient lookup and mapping arguments unchanged.

In `Syntax/Reduction.lean`, `Frame.recr` generalizes to `s : Fin ι.totalSorts`, and `WHRed` adds the untyped auxiliary $\iota$ rule (matching the untyped design of `WHRed.iota` in `Syntax/Reduction.lean`, allowing distinct `ls₂`/`ps₂` that are unified by `Defeq.ind_inj` in subject reduction):

$$\frac{\mathsf{aux} := (E.\mathrm{get}\;\eta).\mathrm{block}.\mathrm{auxSorts}\;a \qquad c' := c.\mathrm{cast}\;\mathsf{aux.nctors\_eq.symm}}{E \vdash \mathsf{recr}\;\eta\;(M+a)\;ls_1\;l\;ps_1\;ms\;mins\;is\;(\mathsf{ctor}\;\mathsf{aux.head}\;\mathsf{aux.sort}\;c'\;ls_2\;ps_2\;fds\;recFds) \;\leadsto\; (E.\mathrm{get}\;\eta).\mathrm{block}.\mathrm{auxIotaRhs}\;E\;\eta\;ls_1\;l\;ps_1\;ms\;mins\;a\;c\;fds\;recFds} \;\;(\mathsf{auxIota})$$

### 1.2 Total Head Renamings, Genuine-Prefix Lookup, and Inductive Blocks

Because `Sigs.Prefix ζ₁ ζ₂` (`Syntax/Sig.lean`) consists solely of literal right-extensions (`refl` and `step`), there is no `Sigs.Prefix` lifting `pre : ζ₁ ⟶ ζ₂` underneath a shared final signature `sig₀`. We therefore separate **prefix morphisms** (used for environment extension, lookup, and typing transport) from **total kind-preserving head renamings** (used for syntactic transport and formal-self instantiation):

```lean
abbrev HeadRen (ζ₁ ζ₂ : Sigs) : Type := ∀ {sig : Sig}, Head ζ₁ sig → Head ζ₂ sig

def HeadRen.id : HeadRen ζ ζ := fun η => η
def HeadRen.comp (r₂ : HeadRen ζ₂ ζ₃) (r₁ : HeadRen ζ₁ ζ₂) : HeadRen ζ₁ ζ₃ := fun η => r₂ (r₁ η)
def Sigs.Prefix.toHeadRen (pre : ζ₁ ⟶ ζ₂) : HeadRen ζ₁ ζ₂ := fun η => η.map pre

def HeadRen.liftSelf (r : HeadRen ζ₁ ζ₂) (sig₀ : Sig) : HeadRen (ζ₁.snoc sig₀) (ζ₂.snoc sig₀)
  | _, .here => .here
  | _, .there η => .there (r η)

def HeadRen.install (r : HeadRen ζ₁ ζ₂) (η₀ : Head ζ₂ sig₀) : HeadRen (ζ₁.snoc sig₀) ζ₂
  | _, .here => η₀
  | _, .there η => r η
```

Define the **total** syntactic head-renaming action `Expr.mapHead (r : HeadRen ζ₁ ζ₂) : Expr ζ₁ ℓ n → Expr ζ₂ ℓ n` structurally on all constructors of `Expr` (applying `r` to every head in `.const`, `.ind`, `.ctor`, `.recr`, `.quot`, `.quotMk`, `.quotLift`, `.quotInd`, and recursing into all subterms), and lift it pointwise to telescopes `Ctx.mapHead r`. Write `e.instSelf η₀ := e.mapHead (HeadRen.id.install η₀)`.

**Lemma 1.1 (Algebra and naturality of `mapHead`).** For all `ζ₁, ζ₂, ζ₃`, all head renamings `r : HeadRen ζ₁ ζ₂`, `r₂ : HeadRen ζ₂ ζ₃`, all prefixes `pre : ζ₁ ⟶ ζ₂`, all expressions `e : Expr ζ₁ ℓ n`, renamings `ρ : Ren n m`, substitutions `σ : Subst ζ₁ ℓ n m`, and level instantiations `ls : Param ℓ → Level ℓ'`:

1. `mapHead_id`: `e.mapHead HeadRen.id = e`, and `mapHead_comp`: `(e.mapHead r).mapHead r₂ = e.mapHead (r₂.comp r)`.
2. `mapHead_prefix`: `e.map pre = e.mapHead pre.toHeadRen`.
3. `mapHead_rename`, `mapHead_wkN`, `mapHead_instL`: `(e.rename ρ).mapHead r = (e.mapHead r).rename ρ`, `(e.wkN k).mapHead r = (e.mapHead r).wkN k`, and `e{ls}.mapHead r = (e.mapHead r){ls}`.
4. `mapHead_subst` (total): `(e.subst σ).mapHead r = (e.mapHead r).subst (fun v => (σ v).mapHead r)`.
5. `HeadRen` composition laws: `(r₂.comp r).liftSelf sig₀ = (r₂.liftSelf sig₀).comp (r.liftSelf sig₀)`; `HeadRen.id.liftSelf sig₀ = HeadRen.id`; `(HeadRen.id.install (η₁.map pre)).comp (pre.toHeadRen.liftSelf sig₀) = pre.toHeadRen.comp (HeadRen.id.install η₁)` for every `η₁ : Head ζ₁ sig₀`; and `(HeadRen.id.install (Head.here.map pre₀)).comp (((Sigs.Prefix.step .refl).trans pre₀).toHeadRen.liftSelf sig₀) = pre₀.toHeadRen` for every genuine prefix `pre₀ : ζ₀.snoc sig₀ ⟶ ζ₂`.
6. Identical identity, composition, prefix, substitution (`Ctx.substN`), and level-instantiation laws hold for `Ctx.mapHead`.

*Proof.* (1)–(4) follow by direct structural induction on `e` (under `lam`, `forallE`, `letE`, using `(σ.lift v).mapHead r = (fun w => (σ w).mapHead r).lift v` by `Fin.lastCases` and `mapHead_wkN`). Because `mapHead` is total on all `Expr` constructors, no side condition on heads is required in (4).

(5) is verified by case split on `Head` (`here` vs `there η`): for the last equation, on `.here` both sides yield `Head.here.map pre₀`; on `.there η` the LHS yields `η.map ((.step .refl).trans pre₀) = (Head.there η).map pre₀` by `(Head.functor _).map_comp` (`Syntax/Sig.lean`). (6) follows by induction on `Tele`. $\square$

Define the syntactic family-only predicate `NoSelfCtorRecr {ζ ι ℓ n} : Expr (ζ.snoc (.inductive ι)) ℓ n → Prop` structurally on `Expr`: it returns `False` on `.ctor Head.here ...` and `.recr Head.here ...`, returns `True` on `.var` and `.sort`, and recurses conjunctively into every expression subterm of every constructor (including `.ind Head.here`, `.const`, `.ind (.there _)`, `.ctor (.there _)`, `.recr (.there _)`, `.quot*`, `.app`, `.lam`, `.forallE`, `.letE`).

Since `r.liftSelf (.inductive ι)` maps every `.there _` to a `.there _`, `NoSelfCtorRecr` is preserved by `mapHead (r.liftSelf (.inductive ι))`, `rename`, `wkN`, and `instL` by structural induction on `e`.

We define `RecField`, `AuxCtor`, `AuxSort`, and the extended `Inductive ζ ι` in `Syntax/Inductive/Basic.lean` (noting `Tele.Forall` takes both the prefix telescope and the entry, `Data/Tele.lean`):

```lean
structure RecField (ζ : Sigs) (ι : IndSig) (nfields arity : Nat)
    (target : Fin ι.totalSorts) where
  tele : Ctx ζ ι.nlevels (ι.nparams + nfields) (ι.nparams + nfields + arity)
  indices : Fin (ι.allNindices target) →
    Expr (ζ.snoc (.inductive ι)) ι.nlevels (ι.nparams + nfields + arity)
  indices_noSelf : ∀ i, NoSelfCtorRecr (indices i)

structure AuxCtor (ζ : Sigs) (ι : IndSig) (a : Fin ι.nnested)
    (asig : AuxCtorSig ι.totalSorts) where
  ihTele : (f : Fin asig.nIhs) →
    Ctx (ζ.snoc (.inductive ι)) ι.nlevels
      (ι.nparams + asig.ctorNfields + asig.ctorNrecFields)
      (ι.nparams + asig.ctorNfields + asig.ctorNrecFields + asig.ihArity f)
  ihIndices : (f : Fin asig.nIhs) →
    (i : Fin (ι.allNindices (asig.ihTarget f))) →
    Expr (ζ.snoc (.inductive ι)) ι.nlevels
      (ι.nparams + asig.ctorNfields + asig.ctorNrecFields + asig.ihArity f)
  ihTele_noSelf : ∀ f, Tele.Forall (fun _ t => NoSelfCtorRecr t) (ihTele f)
  ihIndices_noSelf : ∀ f i, NoSelfCtorRecr (ihIndices f i)

structure AuxSort (ζ : Sigs) (ι : IndSig) (a : Fin ι.nnested) where
  containerSig : IndSig
  head : Head ζ (.inductive containerSig)
  sort : Fin containerSig.nsorts
  nindices_eq : containerSig.nindices sort = ι.auxNindices a
  nctors_eq : containerSig.nctors sort = ι.auxNctors a
  ctorArity_eq : ∀ c : Fin (ι.auxNctors a),
    let c' := c.cast nctors_eq.symm
    (containerSig.ctors sort c').nfields = (ι.auxCtors a c).ctorNfields ∧
    (containerSig.ctors sort c').nrecFields = (ι.auxCtors a c).ctorNrecFields
  levels : Fin containerSig.nlevels → Level ι.nlevels
  params : Fin containerSig.nparams → Expr (ζ.snoc (.inductive ι)) ι.nlevels ι.nparams
  params_noSelf : ∀ p, NoSelfCtorRecr (params p)
  ctors : (c : Fin (ι.auxNctors a)) → AuxCtor ζ ι a (ι.auxCtors a c)

structure Inductive (ζ : Sigs) (ι : IndSig) where
  level : Level ι.nlevels
  params : Ctx ζ ι.nlevels 0 ι.nparams
  indices : (s : Fin ι.nsorts) → Ctx ζ ι.nlevels ι.nparams (ι.nparams + ι.nindices s)
  ctors : (s : Fin ι.nsorts) → (c : Fin (ι.nctors s)) → Ctor ζ ι s (ι.ctors s c)
  auxSorts : (a : Fin ι.nnested) → AuxSort ζ ι a
```

Here `Ctor ζ ι s csig` keeps `ordinary`, `targetIndices`, and `RecField.tele` in `ζ`, while `RecField.indices` lives uniformly in `ζ.snoc (.inductive ι)` with `NoSelfCtorRecr` for every `target : Fin ι.totalSorts` (any index expression already in `ζ` embeds directly via `.there`).

The functorial action `I.map (pre : ζ₁ ⟶ ζ₂) : Inductive ζ₂ ι` maps `params`, `indices`, `ordinary`, `targetIndices`, and `RecField.tele` via `pre`, and maps `RecField.indices` and each `auxSorts a`'s `params`, `ihTele`, `ihIndices` via `mapHead (pre.toHeadRen.liftSelf (.inductive ι))` (preserving `NoSelfCtorRecr`), sending `aux.head ↦ aux.head.map pre`.

By Lemma 1.1(1,5), `Inductive.functor ι : Sigs ⥤ Type` satisfies `map_id` and `map_comp`, so `Entry.functor`, `Entry.blockNatTrans`, and `Env.get_map` (`Syntax/Env.lean`) hold unchanged.

**Lemma 1.2 (Genuine-prefix block-lookup square).** Suppose `E₀ : Env ζ₀`, `I₀ : Inductive ζ₀ ι`, and `pre₀ : (E₀.snoc (.inductive I₀)).as ⟶ E₂.as` is a genuine environment prefix. Set `η₂ := Head.here.map pre₀.sigs` and `pre_base : E₀.as ⟶ E₂.as := (.step .refl) ≫ pre₀`. Then:

1. `(E₂.get η₂).block = I₀.map pre_base.sigs`.
2. For every `a : Fin ι.nnested`, `((E₂.get η₂).block.auxSorts a).head = (I₀.auxSorts a).head.map pre_base.sigs`.
3. For every `e : Expr (ζ₀.snoc (.inductive ι)) ℓ n` stored in `I₀` (`fd.indices i`, `(I₀.auxSorts a).params q`, an entry of `ihTele f`, or `ihIndices f i`), installing its mapped copy in `(E₂.get η₂).block` at `η₂` equals mapping `e` directly along the genuine prefix `pre₀`: `(e.mapHead (pre_base.sigs.toHeadRen.liftSelf (.inductive ι))).instSelf η₂ = e.map pre₀.sigs`.
4. For any further prefix `pre : E₁.as ⟶ E₂.as` and `η₁ : Head ζ₁ (.inductive ι)` with `e₁` stored in `(E₁.get η₁).block`, `(e₁.mapHead (pre.sigs.toHeadRen.liftSelf (.inductive ι))).instSelf (η₁.map pre.sigs) = (e₁.instSelf η₁).map pre.sigs`.

*Proof.* (1) follows from `Env.get_map` (`Syntax/Env.lean`) and `Env.get (.snoc E₀ (.inductive I₀)) .here = (.inductive I₀).map (.step .refl)`. (2) is immediate from `Inductive.map`. (3) and (4) follow directly from Lemma 1.1(1,2,5). $\square$

For an installed head `η : Head ζ (.inductive ι)` in `E : Env ζ` with `I := (E.get η).block`, `a : Fin ι.nnested`, `aux := I.auxSorts a`, `ls : Fin ι.nlevels → Level ℓ`, and `ps : Fin ι.nparams → Expr ζ ℓ n`, define:

- `auxLevels I a ls : Fin aux.containerSig.nlevels → Level ℓ := fun k => (aux.levels k){ls}`;
- `auxParams I η a ls ps : Fin aux.containerSig.nparams → Expr ζ ℓ n := fun q => ((aux.params q).instSelf η){ls}.subst ps`;
- `viewLevel E η ls : Fin ι.totalSorts → Level ℓ` returning `I.level{ls}` on primary `s = Fin.castAdd N s₀` and `(E.get aux.head).block.level{auxLevels I a ls}` on auxiliary `s = Fin.natAdd M a`.

The unified type former, index telescope, motive, field telescope, IH, case, recursor, and $\iota$ definitions (extending `Syntax/Inductive/{Recursor,Iota}.lean`) are:

- `sortType E η s ls ps is`: `.ind η s₀ ls ps is` on `s = Fin.castAdd N s₀`; `.ind aux.head aux.sort (auxLevels I a ls) (auxParams I η a ls ps) (is ∘ Fin.cast aux.nindices_eq)` on `s = Fin.natAdd M a`. Its sort level is `viewLevel E η ls s`.
- `allIndexTele E η ls s ps` and `allIndexType E η ls s ps is i`: `I.indexTele`/`I.indexType` on primary `s₀`; `(E.get aux.head).block.indexTele`/`indexType` at `auxLevels` and `auxParams` (cast by `aux.nindices_eq`) on auxiliary `M + a`.
- `motiveTele E η ls ps s := allIndexTele E η ls s ps ++ [sortType E η s ls (ps.wkN _) boundIndices]`; `motiveType E η ls ps l s := Ctx.pi (.sort l) (motiveTele E η ls ps s)`; `motiveResult m is maj := (m.apps is).app maj`.
- `allFieldTele E η ls ps s c`: `(I.ctors s₀ c).fieldTele E η ls ps` on primary `s₀` (where `RecField.instantiatedType` uses `sortType E η target ...` with `((fd.indices i).instSelf η){ls}`); `((E.get aux.head).block.ctors aux.sort c').fieldTele E aux.head (auxLevels I a ls) (auxParams I η a ls ps)` on auxiliary `M + a` (with `c' := c.cast aux.nctors_eq.symm`).
- `allTargetIndex E η ls ps fds s c`: `(I.ctors s₀ c).targetIndex ls ps fds` on primary `s₀`; `((E.get aux.head).block.ctors aux.sort c').targetIndex (auxLevels I a ls) (auxParams I η a ls ps) fds ∘ Fin.cast aux.nindices_eq.symm` on auxiliary `M + a`.
- For auxiliary `(M + a, c)` and `f : Fin (ι.auxCtors a c).nIhs` with `j := (ι.auxCtors a c).ihFieldPos f`, `k := (ι.auxCtors a c).ihArity f`, `t := (ι.auxCtors a c).ihTarget f`, `ac := aux.ctors c`: given `fds : Fin n_o → Expr ζ ℓ n` and `recFds : Fin n_r → Expr ζ ℓ n`, set `σ_all := Fin.append (Fin.append ps fds) recFds : Subst ζ ℓ (ι.nparams + n_o + n_r) n`, `Δ_f := Ctx.substN σ_all k ((ac.ihTele f).instSelf η){ls}`, `is_f i := ((ac.ihIndices f i).instSelf η){ls}.subst (σ_all.liftN k)`, and `r_f := (Fin.append fds recFds) j : Expr ζ ℓ n`.

  Because `Expr.applyBound_eq_apps` (`Syntax/Expr/Application.lean`) defines `e.applyBound k = (e.wkN k).apps (fun i : Fin k => .var (Fin.natAdd n i)) : Expr ζ ℓ (n + k)`, `r_f.applyBound k` lives directly over `n + k` variables with no extra weakening:
  - `auxIHTypeWith E η ls ms ps a c fds recFds f := Ctx.pi (motiveResult ((ms t).wkN k) is_f (r_f.applyBound k)) Δ_f`;
  - `auxIotaIH E η ls l ps ms mins a c fds recFds f := Ctx.lam (.recr η t ls l (fun p => (ps p).wkN k) (fun t' => (ms t').wkN k) (fun t' c₁ => (mins t' c₁).wkN k) is_f (r_f.applyBound k)) Δ_f`.
- In the field-telescope context `Γ ++ allFieldTele E η ls ps (M + a) c` (length `n + n_o + n_r`), taking `ps_f := fun p => (ps p).wkN (n_o + n_r)`, `fds_f := boundVars n n_o n_r`, `recFds_f := boundVars (n + n_o) n_r 0`, `ms_f := fun t' => (ms t').wkN (n_o + n_r)` gives `AuxCtor.ihType` and `AuxCtor.ihTele` (a `Ctx.ofTypes` telescope of length `asig.nIhs` whose binders may depend on all public fields but not on earlier IH values).

Distinct auxiliary views `a₁ ≠ a₂ : Fin ι.nnested` keep distinct view slots and per-view constructor injectivity without claiming that distinct views always yield distinct semantic labels after motive instantiation (instantiating two zero-arity motives by `True` merges their `Prop` types and proof labels via `TypeTheory/Syntactic/Universe.lean`).
- `caseTele E η ls ps ms s c := allFieldTele E η ls ps s c ++ allIhTele E η ls ps ms s c`; `caseType` applies `ms s` to `allTargetIndex` and the public constructor term (`.ctor η s₀ c ...` for primary, `.ctor aux.head aux.sort c' (auxLevels ...) (auxParams ...) fds_c recFds_c` for auxiliary); `caseFnType := Ctx.pi caseType caseTele`.
- `recrTele E η s ls l := I.params{ls} ++ motiveBinders ++ caseBinders ++ motiveTele E η ls (var params) s` (length `ι.allRecrEnd s`).
- `auxIotaLhs E η ls l ps ms mins a c fds recFds := .recr η (M + a) ls l ps ms mins (allTargetIndex E η ls ps fds (M + a) c) (.ctor aux.head aux.sort c' (auxLevels ...) (auxParams ...) fds recFds)`; `auxIotaRhs := (((mins (M + a) c).apps fds).apps recFds).apps (auxIotaIHs ...)`; `auxIotaType := motiveResult (ms (M + a)) (allTargetIndex E η ls ps fds (M + a) c) (.ctor aux.head aux.sort c' ...)`.

### 1.3 Sufficient Certificate, Calculus Disciplines, and Installed Witness

**Definition 1.3 (Restricted derivations `⊢_K` and family-only judgment `DefeqNoRec`).** For an environment `E` and a collection `K` of permitted head rules (specified per head `η` and rule kind `indDF`, `ctorDF`, `recrDF`, `iota`, `auxIota`, `etaStruct`, `constDF`, `delta`, `quotDF`, `quotMkDF`, `quotLiftDF`, `quotIndDF`, `quotIota`), write $E[\Gamma] \vdash_K e_1 \equiv e_2 : t$ for a `Defeq E` derivation in which **every** head-rule application anywhere in the proof tree (including conversion premises) belongs to `K`.

Call `K` **quotient-regular** if for every quotient head `Q`, `quotMkDF(Q) ∈ K → quotDF(Q) ∈ K`.

For `E₀ : Env ζ₀`, `I : Inductive ζ₀ ι`, and `E' := E₀.snoc (.inductive I)`, the **family-only judgment** `DefeqNoRec` ($E'[\Gamma] \vdash_{\mathrm{nr}} e_1 \equiv e_2 : t$) is the rule set `K_F` allowing: (1) all rules of `Defeq` at every strictly earlier head `.there η'`; (2) `indDF` at `Head.here`; and (3) none of `ctorDF`, `recrDF`, `iota`, `auxIota`, or `etaStruct` at `Head.here`.

Note `K_F` is quotient-regular because every quotient head in `E'` is strictly earlier. Write `TypeEq_nr E' Γ A B` for a `TypeEq` chain (`Typing/TypeEq.lean`) whose individual `Defeq` links are all in `DefeqNoRec E'`. Every `DefeqNoRec E'` derivation embeds directly into `Defeq E'`.

**Definition 1.4 (Calculus disciplines `(M9)`: `Subsingleton`, `IsStructure`, and `RecAllowed`).** These are definitions and use-site rules of the calculus, not per-block acceptance tests:

- `Inductive.Subsingleton I` (`Syntax/Inductive/LargeElimination.lean`) requires **`ι.nnested = 0`** alongside `∀ s, ∀ c c' : Fin (ι.nctors s), c = c'` and `∀ s c, (I.ctors s c).Eligible I.level`.
- `Inductive.IsStructure I s c` (`Syntax/Structure.lean`) requires **`no_nested : ι.nnested = 0`** alongside per-sort `ctor_unique` and `no_indices`, block-wide **`no_recursive : ∀ s' c', IsEmpty (Fin (ι.ctors s' c').nrecFields)`** (replacing `sort_unique` so non-recursive mutual blocks with `ι.nsorts > 1` are eligible per sort `s` while forbidding recursive sibling sorts), and **`projectable : ∀ f : Fin (ι.ctors s c).nfields, ((I.ctors s c).ordinary f).level ≤ ((I.ctors s c).ordinary f).level.imax I.level`**.

  By `Level.le_imax_iff`, whenever `I.level` evaluates to `0`, every field's level evaluates to `0`, which accepts universe-polymorphic one-field containers such as `Box.{u} (A : Sort u) : Sort u` and yields field-specific `IsStructure.recAllowed_field`.

  In `IsStructure.projection` (`Syntax/Structure.lean`), sibling sorts `other ≠ s` use constant `T → T` motives (in `Sort (imax u u) = Sort u`, where `T = projType h η ls ps f maj`) and constant identity minors, requiring no `PUnit` witness head.
- `Inductive.LargeElim I := I.Subsingleton ∨ Level.one ≤ I.level` and **`Inductive.RecAllowed I ls l := I.Subsingleton ∨ l ≤ l.imax I.level{ls}`** (`Syntax/Inductive/LargeElimination.lean`) are unchanged from `metalean`.

  Any kernel enforcing a stricter declaration-time elimination mode (`I.LargeElim ∨ l = .zero`) satisfies `I.RecAllowed ls l` automatically via `LargeElim.recAllowed` and `RecAllowed.zero` (`LargeElimination.lean`), and `RecAllowed` is preserved by `instLevel` (`RecAllowed.instL`) and `Inductive.map` (`recAllowed_map`).

**Lemma 1.5 (Relevance propagation).** Suppose `ι.nnested > 0`, `I.RecAllowed ls l`, and `l.rel = true`. Then:

1. `I.level{ls}.rel = true`;
2. for every `a : Fin ι.nnested` with `0 < ι.auxNctors a` whose container level satisfies **relevance domination** `I.level ≤ I.level.imax (I_a.level{ℓ_a})` (equivalently, by `Level.le_imax_iff` in `Level/Quot/Order.lean`, `∀ ν, I_a.level{ℓ_a}.eval ν = 0 → I.level.eval ν = 0`), we have `I_a.level{ℓ_a{ls}}.rel = true`.

*Proof.* By `Level/Quot/Relevance.lean`, `l.rel = true` means `l ≠ .zero`. Since `ι.nnested > 0`, `I.Subsingleton` is false, so `I.RecAllowed ls l` gives `l ≤ l.imax I.level{ls}`. If `I.level{ls} = .zero`, then `∀ ν, I.level{ls}.eval ν = 0`, so `Level.le_imax_iff.mp` gives `∀ ν, l.eval ν = 0`, hence `l = .zero` by `Level.ext` (`Level/Quot/Basic.lean`), contradiction; thus `I.level{ls}.rel = true`.

Similarly, under relevance domination for a view `a` with `0 < ι.auxNctors a`, if `I_a.level{ℓ_a{ls}} = .zero`, then for every `ν : Param ℓ → Nat`, `(I_a.level{ℓ_a}).eval (fun p => (ls p).eval ν) = I_a.level{ℓ_a{ls}}.eval ν = 0`, so `Level.le_imax_iff.mp` gives `I.level{ls}.eval ν = 0`; since `ν` is arbitrary, `I.level{ls} = .zero` by `Level.ext`, contradiction. Hence `I_a.level{ℓ_a{ls}}.rel = true`. $\square$

*(Remark: Relevance domination is strictly weaker than exact level equality `I_a.level{ℓ_a} = I.level`. For example, given an earlier `PropBox (P : Prop) : Type | mk : P → PropBox P`, the primary proposition `T : Prop | node : PropBox T → T` with auxiliary view `PropBox T` and one IH slot on `mk`'s payload satisfies `0 ≤ 0.imax 1 = 1` and all certificate conditions below, while `Bad : Type | node : PBox Bad → Bad` with a non-empty `PBox (A : Type) : Prop | mk : A → PBox A` fails `1 ≤ 1.imax 0 = 0`.)*

*(Meanwhile, an empty `Prop` container view `VoidP (X : Type) : Prop` with zero constructors inside `B : Type | node : VoidP B → B` has `ι.auxNctors a = 0`, so condition `(M6)` is vacuous and requires no inequality there.)*

**Definition 1.6 (Per-block certificate `InductiveBlockWF E₀ I` and installed witness `InductiveWF E η`).** Given `E₀ : Env ζ₀` and `I : Inductive ζ₀ ι`, write `E' := E₀.snoc (.inductive I)`, `I' := (E'.get .here).block` (which equals `I.map (.step .refl)`), and `Γ_P := I.params.map (.step .refl)`. The **per-block declaration checks `(M1)`–`(M8)`** are:

- **(M1) Parameter formation:** `params : TeleWF E₀ (fun _ => True) .nil I.params`.
- **(M2) Unrestricted primary index formation:** `indices s : TeleWF E₀ (fun _ => True) I.params (I.indices s)` for every `s : Fin ι.nsorts`.
- **(M3) Unrestricted ordinary field formation (`FieldWF`):** For every primary constructor `(s, c)` and every ordinary field `fd := (I.ctors s c).ordinary f`, `E₀[I.params ++ ordinaryTeleAux] ⊢ fd.type : .sort fd.level` (no `I.LevelOK` inequality).
- **(M4) Unrestricted primary recursive-field formation (`RecFieldWF`):** For every primary constructor `(s, c)` and every recursive field `fd := (I.ctors s c).recursive f` with target `target : Fin ι.totalSorts`:
  - `TeleWF E₀ (fun _ => True) (I.params ++ ordinaryTele) fd.tele` (no `I.LevelOK` inequality);
  - for every `i : Fin (ι.allNindices target)`, $E'[(I.\mathrm{params} \mathbin{++} \mathrm{ordinaryTele} \mathbin{++} fd.\mathrm{tele}).\mathrm{map}\;(.step\;.refl)] \vdash_{\mathrm{nr}} fd.\mathrm{indices}\;i : I'.\mathrm{allIndexType}\;E'\;\mathrm{Head.here}\;\mathrm{id}_L\;\mathrm{target}\;\mathrm{wk}_P\;fd.\mathrm{indices}\;i$ (where `((fd.indices).mapHead ((.step .refl).toHeadRen.liftSelf _)).instSelf .here = fd.indices` by Lemma 1.2(3) at `pre₀ = .refl`).
- **(M5) Primary constructor return indices:** `I.IdxWF E₀ (I.params ++ ordinaryTele) s Level.param varParams (I.ctors s c).targetIndices`.
- **`AuxSortWF E₀ I a`** (for each `a : Fin ι.nnested`, writing `aux := I.auxSorts a`, `η_a := aux.head`, `s_a := aux.sort`, `I_a := (E₀.get η_a).block`, `I'_a := (E'.get (.there η_a)).block`, `ℓ_a := aux.levels`, `q_a := aux.params`):
  - **(M6) Relevance domination on inhabited views:** If `0 < ι.auxNctors a`, then `I.level ≤ I.level.imax (I_a.level{ℓ_a})` in `Level ι.nlevels`.
  - **(M7) Family-only container parameters:** For every `q : Fin aux.containerSig.nparams`, $E'[\Gamma_P] \vdash_{\mathrm{nr}} q_a\;q : I'_a.\mathrm{paramType}\;\ell_a\;q_a\;q$ (together with `aux.params_noSelf q`).
  - **(M8) Auxiliary constructor IH-slot certificates (`AuxCtorWF`):** For every `c : Fin (ι.auxNctors a)` (`c' := c.cast aux.nctors_eq.symm`, `asig := ι.auxCtors a c`, `ac := aux.ctors c`), let `Δ_F := (I'_a.ctors s_a c').fieldTele E' (.there η_a) ℓ_a q_a` (looking up the container constructor in `E'`, where `I'_a = I_a.map (.step .refl)` by `Env.get_map` and any formal-self recursive index of `I_a` is transported by `liftSelf` then installed at `.there η_a` per Lemmas 1.1–1.2, `Syntax/Env.lean`), `Γ_F := Γ_P ++ Δ_F`, and `fieldTy j := Ctx.get (Fin.natAdd ι.nparams j) Γ_F`: for every `f : Fin asig.nIhs` (`j := asig.ihFieldPos f`, `t := asig.ihTarget f`):
    - `TeleWF_nr E' (fun _ => True) Γ_F (ac.ihTele f)` (with `ac.ihTele_noSelf f`);
    - for every `i : Fin (ι.allNindices t)`, $E'[\Gamma_F \mathbin{++} ac.\mathrm{ihTele}\;f] \vdash_{\mathrm{nr}} ac.\mathrm{ihIndices}\;f\;i : I'.\mathrm{allIndexType}\;E'\;\mathrm{Head.here}\;\mathrm{id}_L\;t\;\mathrm{wk}_P\;(ac.\mathrm{ihIndices}\;f)\;i$ (with `ac.ihIndices_noSelf f i`);
    - **Conversion witness:** `TypeEq_nr E' Γ_F (fieldTy j) (Ctx.pi (sortType E' Head.here t id_L wk_P (ac.ihIndices f)) (ac.ihTele f))`.
- **`InductiveBlockWF E₀ I`:** The conjunction of `(M1)`–`(M8)`. **`EntryWF E₀`** (`Typing/Env/Defs.lean`) is unchanged on `.axiom`, `.opaque`, `.def`, `.quot`, and requires `InductiveBlockWF E₀ I` on `.inductive I`; **`EnvWF`** (`Typing/Env/Defs.lean`) is unchanged.
- **(M10) Installed-witness choice (`InductiveWF E η`):** For any raw environment `E : Env ζ` and `η : Head ζ (.inductive ι)`, define `InductiveWF E η : Prop` as:
  $$\mathsf{InductiveWF}\;E\;\eta \;:=\; \exists\,\zeta_0\;(E_0 : \mathsf{Env}\;\zeta_0)\;(I_0 : \mathsf{Inductive}\;\zeta_0\;\iota)\;(pre_0 : (E_0.\mathrm{snoc}\;(\mathsf{.inductive}\;I_0)).\mathrm{as} \longrightarrow E.\mathrm{as}),\;\eta = \mathsf{Head.here.map}\;pre_0.\mathrm{sigs} \;\wedge\; \mathsf{EnvWF}\;E_0 \;\wedge\; \mathsf{InductiveBlockWF}\;E_0\;I_0.$$
This is a representation choice for installed witnesses, not an additional per-block test after checking an entry in a certified prefix.

Bundling `EnvWF E₀` yields `hB_a : InductiveWF E η_a` for every earlier container head `η_a` in **any raw environment `E`** (by `EnvWF.inductiveWF` on `E₀` and prefix composition `pre_a ≫ pre_base`), while keeping `InductiveWF E η : Prop` proof-irrelevant so `RawFamily.iSup_eq` (`Semantics/Interpretation.lean`) collapses typed suprema in `rawInterpret`.

Any dependency-indexed `Prop` certificate supplying the required earlier witnesses would serve the same role. For well-formed `hE : EnvWF E`, `EnvWF.inductiveWF hE η : InductiveWF E η` follows immediately by induction on `hE` (`EnvWF.comap` supplies `EnvWF E₀`, generalizing `Typing/Env.lean`).

The Lean definition (`Typing/Env/Defs.lean`) takes a set of head rules `K`, by default the full set, and its body has two further conjuncts, `HeadRuleSet.MapsTo pre₀.sigs .noRec K` and `K.QuotRegular`. `InductiveWF E η` in this document is the instance at the full set, which is equivalent to the displayed body (`InductiveWF.all_iff`, `:72`).

### 1.4 Typing and Computation Rules

In `Typing/Defs.lean`:

- `indDF` and `etaStruct` keep their existing premises (primary sorts `Fin ι.nsorts` only; `etaStruct` applies to any primary sort `s : Fin ι.nsorts` carrying `IsStructure` with `no_nested : ι.nnested = 0`, `ctor_unique`, `no_indices`, block-wide `no_recursive`, and `projectable`, without `sort_unique`).
- `ctorDF` keeps its shape, using the updated `recursiveFieldExpr` (`sortType E η (recursiveTarget f) ...`).
- `recrDF` generalizes `s : Fin ι.totalSorts`, `ms` over `Fin ι.totalSorts`, `mins` over `allNctors`, `is` over `allNindices s`, and `maj` typed at `sortType E η s ls ps₁ is₁`, keeping `metalean`'s `(E.get η).block.RecAllowed ls l` (`(M9)`).
- `iota` (primary `s : Fin ι.nsorts`, `c : Fin (ι.nctors s)`) keeps its shape with `RecAllowed ls l`, `ms`/`mins` over `Fin ι.totalSorts`, and updated `recursiveFieldExpr`.
- **`auxIota` (for `a : Fin ι.nnested`, `c : Fin (ι.auxNctors a)`):** Given `(E.get η).block.RecAllowed ls u`, reflexive typings `hps`, `hms`, `hmins`, container field typings `hfields` and `hrecFields` at `auxLevels`/`auxParams`, `htype : E[Γ] ⊢ auxIotaType ... : .sort u`, `hlhs : E[Γ] ⊢ auxIotaLhs ... : auxIotaType ...`, and `hrhs : E[Γ] ⊢ auxIotaRhs ... : auxIotaType ...`, concludes `E[Γ] ⊢ auxIotaLhs ... ≡ auxIotaRhs ... : auxIotaType ...`.

---

## 2. Result A and Specification B

### 2.1 Result A (Proved in Section 3): Metatheory of Certified Nested Blocks

All three theorem groups of `metalean` hold for the extended theory of §1 under the sufficient certificate and disciplines `(M1)`–`(M10)`:

- **Group 1 — Definitional Inversion (`Metatheory/Injectivity.lean`):**
  - **Theorem 2.1 (`TypeEq.sort_inj`):** `EnvWF E → E[Γ] ⊢ ok → E[Γ] ⊢ .sort l₁ ≡ .sort l₂ typ → l₁ = l₂`.
  - **Theorem 2.2 (`TypeEq.forallE_inj`):** `EnvWF E → E[Γ] ⊢ ok → E[Γ] ⊢ .forallE t₁ t₁' ≡ .forallE t₂ t₂' typ → E[Γ] ⊢ t₁ ≡ t₂ typ ∧ E[Γ.snoc t₁] ⊢ t₁' ≡ t₂' typ`.
  - **Theorem 2.3 (`Defeq.ind_inj`):** For primary `s : Fin ι.nsorts`, `EnvWF E → E[Γ] ⊢ ok → E[Γ] ⊢ .ind η s ls₁ ps₁ is₁ ≡ .ind η s ls₂ ps₂ is₂ : .sort (E.get η).block.level{ls₁} → ls₁ = ls₂ ∧ (∀ p, ∃ t, E[Γ] ⊢ ps₁ p ≡ ps₂ p : t) ∧ (∀ i, ∃ t, E[Γ] ⊢ is₁ i ≡ is₂ i : t)`.
  - **Theorem 2.4 (`TypeEq.quot_inj`):** `EnvWF E → E[Γ] ⊢ ok → E[Γ] ⊢ .quot η l₁ α r ≡ .quot η l₂ α' r' typ → l₁ = l₂ ∧ E[Γ] ⊢ α ≡ α' typ ∧ E[Γ] ⊢ r ≡ r' : Quot.relType α`.
- **Group 2 — Unique Typing (`Metatheory/Unique.lean`):**
  - **Theorem 2.5 (`Defeq.uniqTy`):** `EnvWF E → E[Γ] ⊢ ok → E[Γ] ⊢ e : t₁ → E[Γ] ⊢ e : t₂ → E[Γ] ⊢ t₁ ≡ t₂ typ`.
  - **Theorem 2.6 (`TypeEq.sort_uniq`):** `EnvWF E → E[Γ] ⊢ ok → E[Γ] ⊢ t₁ ≡ t₂ typ → ∃ l, E[Γ] ⊢ t₁ ≡ t₂ : .sort l`.
- **Group 3 — Weak-Head Subject Reduction (`Metatheory/SubjectReduction.lean`):**
  - **Theorem 2.7 (`WHRed.defeq`):** `EnvWF E → E ⊢ e₁ ⤳ e₂ → E[Γ] ⊢ ok → E[Γ] ⊢ e₁ : t → E[Γ] ⊢ e₁ ≡ e₂ : t` (including `WHRed.auxIota` and generalized `Frame.recr`).
  - **Theorem 2.8 (`WHRedS.defeq`):** `EnvWF E → E[Γ] ⊢ ok → E ⊢ e₁ ⤳* e₂ → E[Γ] ⊢ e₁ : t → E[Γ] ⊢ e₁ ≡ e₂ : t`.
  - **Theorem 2.9 (`WHRed.klike_all_defeq`, dispatching to `WHRed.klike_defeq` and `WHRed.klike_aux_defeq`):** For any `s : ι.SortIdx`, `c : Fin (ι.allNctors s)`, `S := sortType E η s ls ps is`, corresponding constructor `C := allCtorTerm` and iota RHS `rhs := allIotaRhs`, if `EnvWF E`, `E[Γ] ⊢ ok`, `E[Γ] ⊢ S : .prop`, `E[Γ] ⊢ maj : S`, `E[Γ] ⊢ C : S`, and `E[Γ] ⊢ .recr η s ls l ps ms mins is maj : t`, then `E[Γ] ⊢ .recr η s ls l ps ms mins is maj ≡ rhs : t`.
  - **Corollary 2.10 (`WHRed.structAuxIota_defeq`):** For `s = .inr a` with container `(η_a, s_a)` satisfying `hstruct : (E.get η_a).block.IsStructure s_a c'`, if `EnvWF E`, `E[Γ] ⊢ ok`, and `E[Γ] ⊢ .recr η (.inr a) ls l ps ms mins is maj : t`, then `E[Γ] ⊢ .recr η (.inr a) ls l ps ms mins is maj ≡ auxIotaRhs E η ls l ps ms mins a c (projTerms maj) hstruct.recursive : t` (one premise fewer than stating `hmaj` separately: `Defeq.recr_inv` recovers `hmaj` and `hstruct.no_indices` aligns the empty index tuple).

### 2.2 Specification B: Sufficient Kernel Contract and Condition Audit

**Specification B (Sufficient contract for a kernel to instantiate Result A).** Suppose a kernel accepts a nested inductive declaration over an already-certified prefix `E₀` (`EnvWF E₀`).

To invoke Result A on the resulting extended environment, it is **sufficient** for the kernel (together with its translation into `metalean`'s syntax) to establish the following four obligations yielding the per-block certificate `(M1)`–`(M8)` and matching the calculus disciplines `(M9)` (with `(M10)` automatic from `EnvWF E₀`):

#### 1. Chronological container views with family-only parameters and relevance domination (`(M1)`, `(M2)`, `(M6)`, `(M7)`)

Primary parameters and indices are well-formed in `E₀` with unrestricted index universes.

Each auxiliary view `a : Fin N` references an already-declared inductive head `η_a` in `E₀` and primary sort `s_a` (with matching index, constructor, and arity counts `nindices_eq`, `nctors_eq`, `ctorArity_eq`), a universe instantiation `ℓ_a` satisfying relevance domination `I.level ≤ I.level.imax (I_a.level{ℓ_a})` whenever `0 < ι.auxNctors a`, and container parameter terms `q_a` carrying `NoSelfCtorRecr` and typed in `DefeqNoRec (E₀.snoc (.inductive I))` over `I.params`.
#### 2. Partitioned constructor layout and family-only IH-slot conversions (`(M3)`, `(M4)`, `(M5)`, `(M8)`)

Each primary constructor's fields are presented in `metalean`'s partitioned `(ordinary ++ recursive)` layout (ordinary fields at their recorded levels, `targetIndices`, and `RecField.tele` well-formed in `E₀` with unrestricted field and binder universes; `RecField.indices` carrying `NoSelfCtorRecr` and `DefeqNoRec` typing).

For each auxiliary view `a` and container constructor `c`, each declared IH slot `f` supplies a public field position `j := ihFieldPos f`, a target view `t`, a binder telescope `ac.ihTele f` and target indices `ac.ihIndices f` carrying `NoSelfCtorRecr` and well-formed in `DefeqNoRec`, and a typed `TypeEq_nr` conversion chain in `DefeqNoRec` from the specialized container field type `fieldTy j` (looked up in `E'`) to `Ctx.pi (sortType E' Head.here t id_L wk_P (ac.ihIndices f)) (ac.ihTele f)`.
#### 3. Identification of kernel operations with the mathematical rules

The kernel's actual typechecking, reduction, recursor-formation, and computation operations correspond to the mathematical rules of §1.1 and §1.4, and its generated recursor types and computation-rule RHSs agree with `recrTele`, `auxIotaRhs`, and the canonical IH expressions `auxIotaIH` (`G_f`) of §1.2 (up to the field permutation normalizing constructor arguments to `ordinary ++ recursive`).

Once `(M1)`–`(M8)` hold, Lemma 3.3(2–3) automatically certifies well-typedness of every canonical recursor and computation rule.
4. **Calculus disciplines (`(M9)`):** `Subsingleton` and `IsStructure` exclude `nnested > 0` (`IsStructure` applies per primary sort `s` of any non-recursive mutual block via block-wide `no_recursive` without `sort_unique` and requires `projectable`, leaving previously declared `N = 0` structural containers such as `Box.{u}` and non-recursive mutual records eligible), and every recursor application respects `I.RecAllowed ls l`.

**Concrete examples certified in `Metatheory/NestedExamples.lean`:** The formalisation certifies `EnvWF` (and instantiates Result A) on:

- `Tree` over `List`, universe-polymorphic `Wrap.{u}` over structural `Box.{u}` (with `boxBlock_isStructure` and concrete Corollary 2.10 computations `boxWrap_structAuxIota` / `boxWrap_structAuxIota_beta`), and nested-of-nested `Forest` over `Tree` over `List`;
- `BigIx : Type 1 → Type` (unrestricted primary index universe in `(M2)`), and universe-polymorphic `RGBox.{u} (A : Sort u) : Sort u | mk : A → RGBox A` with `RGTree.{u} : Sort u | node : (Prop → RGBox RGTree) → RGTree` (unrestricted recursive-field inner binder `p : Prop` at `I.level = u` in `(M4)`);
- `PropBox (P : Prop) : Type | mk : P → PropBox P` with `T : Prop | node : PropBox T → T` (unequal outer and container result levels permitted by `(M6)` and per-view sort witnesses), and `VoidP (X : Type) : Prop` (zero constructors) inside `B : Type | node : VoidP B → B` (vacuous `(M6)` when `ι.auxNctors a = 0`);
- negative-container `Neg`/`B` (demonstrating that Result A holds while consistency fails), `FunTree (A : Type) : Type | node : (A → FunBox A (FunTree A)) → FunTree A` (auxiliary IH slot with inner binder `ihArity = 1`), `IxTree : Type | node : (P : Prop) → IxList IxTree P → IxTree` (constructor-bearing auxiliary view over an indexed container with `auxNindices = 1`, `auxNctors = 2`, and non-empty `RecField.indices` / `AuxCtor.ihIndices`), and `P : Prop → Prop | roll : P (P True) → P True` (recursive target index mentioning the current former in `(M4)` at `N = 0`).

In contrast, a declaration whose container parameter mentions the block's own recursor (such as `SelfR` with `SelfR.rec` inside a container parameter) violates `NoSelfCtorRecr` in `(M7)` and is outside the certificate.

#### Audit of Conditions `(M1)`–`(M10)`

The ten items fall into three categories: **per-block declaration checks `(M1)`–`(M8)`**, **calculus disciplines `(M9)`**, and **installed-witness representation `(M10)`**. Together they form a **sufficient** interface for Result A (not claimed to be the weakest possible necessary interface for every block).

#### `(M1)` `I.params` well-formed in `E₀`

- **Kind:** Per-block check
- **Where Result A Uses It:** Forms the generic parameter world and semantic parameter telescope at Stage F (`Semantics/Soundness/Constructor/Types.lean`), including the domain of the specialization map for `q_a`; used in syntactic substitution congruence (`Typing/Telescope.lean`, Lemma 3.3(1)) and `recrTele` formation. In the raw rank bound (Lemma 3.5(2)), only *predecessor scoping* in `ζ₀`—not the typing derivation—is used (`Semantics/Syntax/Rank.lean`).

#### `(M2)` `I.indices` well-formed in `E₀` (unrestricted universes)

- **Kind:** Per-block check
- **Where Result A Uses It:** Supplies syntactic and semantic formation of the motive's index prefix (`Semantics/Soundness/Function/Motive.lean`), lookup and substitution of index variables (including for an earlier head specialized as a view), and indirectly the model of family formation (`Typing/Defs.lean`) and `Defeq.ind_inj`. No upper bound on index universes is consumed.

#### `(M3)` `fd.type : .sort fd.level` in `E₀` (no `LevelOK`)

- **Kind:** Per-block check
- **Where Result A Uses It:** Forms the strictly earlier constructor payload at Stage F and interprets ordinary field types and their dependent prefixes. The recorded level `fd.level` is used by `N = 0` proof-field recovery (`Semantics/Soundness/Recursor/Iota.lean`), `Ctor.Eligible`, and the universe of structural projection motives (`Typing/Structure.lean`). As with `(M1)`, only predecessor scoping enters the rank proof.

#### `(M4)` `RecField.tele` in `E₀` (no `LevelOK`); `RecField.indices` with `NoSelfCtorRecr` + `DefeqNoRec`

- **Kind:** Per-block check
- **Where Result A Uses It:** Supplies the source telescope, indices, and type of a selected applied major, the full public field telescope, and target images and case types (`Semantics/Soundness/Recursor/Fields.lean`). The `DefeqNoRec` index witness is interpreted at Stage F (Lemma 3.9), including when `N = 0` (e.g. `P : Prop → Prop | roll : P (P True) → P True`). In Lemma 3.5, only the raw `NoSelfCtorRecr` head restriction enters the rank bound.

#### `(M5)` `targetIndices` well-formed in `E₀`

- **Kind:** Per-block check
- **Where Result A Uses It:** Computes result indices from parameters and ordinary fields; used to type public constructors, identify major indices in auxiliary cases, and align untyped redexes in subject reduction (`Typing/Inductive.lean`, `Semantics/Soundness/Recursor/Fields.lean`, `Semantics/Soundness/Rules/Inductive.lean`, Lemmas 3.13 and 3.17).

#### `(M6)` Relevance domination `I.level ≤ I.level.imax (I_a.level{ℓ_a})` when `0 < ι.auxNctors a`

- **Kind:** Per-block check
- **Where Result A Uses It:** Used in Lemma 1.5(2) and Lemma 3.13 to discharge `hcar` in `rawInterpret_ctor_typed` (`Semantics/Interpretation.lean`) for relevant-motive `auxIota`. Not needed when `ι.auxNctors a = 0` (empty views have no `auxIota` branch, no structural observation, and bottom `rawRecCase`, `Semantics/Interpretation/Recursor/Case.lean`).

#### `(M7)` Earlier `η_a` in `E₀`, count equalities, `params_noSelf`, `DefeqNoRec` typing of `q_a`

- **Kind:** Per-block check
- **Where Result A Uses It:** Chronology gives the earlier `IndPackage` in `IH` and a strict rank decrease (`η_a.rank < η.rank`); counts align public fields and constructor tags at a fixed view; `params_noSelf` bounds raw rank in Lemma 3.5; `DefeqNoRec` typing of `q_a` supplies typed actual container parameters before current constructor/recursor rules exist (Lemmas 3.3(1), 3.9, 3.17).

#### `(M8)` `ihTele_noSelf`, `ihIndices_noSelf`, `TeleWF_nr`/`DefeqNoRec`/`TypeEq_nr` conversion `hconv_f` (over `E'`)

- **Kind:** Per-block check
- **Where Result A Uses It:** `NoSelfCtorRecr` bounds raw rank of `fieldTelescope` and `ihSubst` (Lemma 3.5); `TeleWF_nr` and `DefeqNoRec` form the target context; each `TypeEq_nr` link (`Typing/TypeEq.lean`) is interpreted at its own sort and converts the field judgment via `RawJudgment.convert` (`Semantics/Soundness/Judgment.lean`) without unique typing; `RawTyped.applyBound` (`Semantics/Soundness/Telescope/Application.lean`) types the applied major.

#### `(M9)` `nnested = 0` in `Subsingleton`/`IsStructure`, block-wide `no_recursive` and per-sort `projectable` in `IsStructure`, `RecAllowed ls l`

- **Kind:** Calculus discipline
- **Where Result A Uses It:** At `N > 0`, excluding `Subsingleton` prevents erased-primary large elimination (Lemma 1.5(1)); at `N = 0`, `Subsingleton` / `Ctor.Eligible` supplies proof-constructor recovery (`Semantics/Soundness/Recursor/Recovery.lean`).

  Per-sort `IsStructure` with `no_nested`, block-wide `no_recursive`, and `projectable` (dropping `sort_unique`, with constant `T → T` sibling motives and identity minors) justifies primary `etaStruct` across non-recursive mutual blocks and earlier containers' structural projections via field-specific `recAllowed_field` and instantiated zero implication `ordinaryLevel_inst_eq_zero_of_eq_zero`. `RecAllowed` is stable under level substitution (`Syntax/Inductive/LargeElimination.lean`).

#### `(M10)` `InductiveWF E η` bundling `EnvWF E₀` (in `Prop`)

- **Kind:** Installed-witness choice
- **Where Result A Uses It:** Supplies installed witnesses `hB_a : InductiveWF E η_a` for earlier containers when defining `RecData.auxIndData` in arbitrary raw environments (`Semantics/Interpretation/Recursor/Typing.lean`), while remaining a `Prop` so `RawFamily.iSup_eq` collapses typed suprema in `rawInterpret` (`Semantics/Interpretation.lean`).

*(Note on `NoSelfCtorRecr` and `DefeqNoRec`: raw head rank assigns both `.ind Head.here` and `.ctor Head.here` the contribution `η.rank - 1`, and only `.recr Head.here` contributes `η.rank` (`Semantics/Syntax/Rank.lean`). Moreover, by induction on a `DefeqNoRec` derivation, its endpoint syntax automatically satisfies `NoSelfCtorRecr` (`Typing/Defs.lean`). Storing `NoSelfCtorRecr` syntactically in `RecField`/`AuxSort`/`AuxCtor` is nevertheless used to define the raw interpreter `rawInterpret` on arbitrary untyped environments before assuming `EnvWF`; a verifier that builds `DefeqNoRec` derivations does not need to re-check endpoint `NoSelfCtorRecr` separately.)*

#### Checks a Kernel Might Perform That Result A Does NOT Use

The following checks are omitted from `(M1)`–`(M10)` and are **not used as independent hypotheses of Result A**. Dropping a check from Result A does **not** by itself mean a kernel aiming for logical consistency can drop it; the last column states what each check is needed for instead (noting that sufficient conditions for a future set-theoretic consistency model of nested inductives are not proved here).

#### **Strict positivity** of specialized container fields (including unmarked / non-IH fields)

- **Why Result A Goes Through Without It:** The domain-model fixed point is taken on a product of *recursor functions* (`Semantics/Interpretation/Recursor/Fixpoint.lean`); each step calls the previous target component by closed application at fixed argument images, so monotonicity, continuity, and directedness need no functorial action on the container parameter.

  Type-former interpretation inspects only the predecessor-scoped primary ordinary payload (`Typing/Inductive.lean`), whose intrinsic predecessor scoping remains essential.
- **What It Is Needed For Instead:** **Logical consistency (`SetSemantics/`) and strong normalization.** As shown by the negative-container example below, dropping positivity allows a closed inhabitant of `False` even while all three theorems of Result A hold.

#### **Upper bounds on ordinary fields and inner recursive binders** (`I.LevelOK` or stricter complete-field tests)

- **Why Result A Goes Through Without It:** Replace `Ctor.wfOrdinaryTeleAux`/`CtorWF.ordinaryTeleAux` with versions concluding `TeleWF ... (fun _ => True)` using the `(M3)` sort witnesses, and replace the intermediate `I.LevelOK` annotation in `InductiveWF.ordinaryClosedWF` (`Typing/Inductive.lean`, `Semantics/Interpretation/Recursor/Fields.lean`).

  Payload formation uses an existential universe for Π, and erased recovery uses `Ctx.pi_prop`. (`RecFieldWF.teleAt`'s numerical bound is lost; its consumer is `SetSemantics/Environment/Inductive/Constructor.lean`.)
- **What It Is Needed For Instead:** **Logical consistency (`SetSemantics/`, preventing Girard's / Hurkens' paradox).** Fitting an inductive in `Sort u` inside a set-theoretic universe requires smallness bounds (e.g. `I.LevelOK`, which accepts `RGBox`/`RGTree`).

#### **Exact container result-level equality** (`I_a.level{ℓ_a} = I.level`)

- **Why Result A Goes Through Without It:** Telescope formation uses each view's own instantiated public result level `viewLevel` as its sort witness (Lemma 3.3(2)), `(M6)` suffices for constructor observation (Lemma 1.5), and the outer motive level governs the result and outer recursive calls. Even `Defeq.ind_inj` in `WHRed.auxIota_defeq` (Lemma 3.17) compares two applications of the *container* head at its own result level and never equates it to the outer level.
- **What It Is Needed For Instead:** **Temporary mutual-block universe uniformity** when checking nested inductives via a temporary mutual block whose sorts share one level, and (for an upper bound) universe smallness in a future set-theoretic model.

#### Container index-level descriptors and maximum-index matching

- **Why Result A Goes Through Without It:** Index types are the earlier container's actual dependent telescope at `q_a`; `(M2)`, `(M4)`, `(M7)`, `(M8)` and semantic telescope substitution supply the needed judgments index by index with existential sort witnesses (`Semantics/Soundness/Function/Motive.lean`). Only the stored arity equality `nindices_eq` is used to identify the tuple.
- **What It Is Needed For Instead:** **Temporary-block metadata checking** in implementations that build a temporary mutual block; not consumed by Result A.

#### **Declaration-time elimination mode** (`I.LargeElim ∨ l = .zero`)

- **Why Result A Goes Through Without It:** The recursor carries an explicit motive level `l` guarded by instantiation-time `RecAllowed ls l`, which is already closed under level substitution (`Syntax/Inductive/LargeElimination.lean`). For `l.rel = true` and `N > 0`, Lemma 1.5 excludes an identically erased outer carrier; at `N = 0`, ordinary subsingleton recovery applies. Result A never compares the number of level parameters of external exported recursors.
- **What It Is Needed For Instead:** **Fixed recursor universe-parameter signatures** in Lean-style kernels (deciding once at declaration time whether a recursor takes an extra motive universe parameter).

#### Completeness, injectivity, or canonical order of IH slots

- **Why Result A Goes Through Without It:** Missing slots produce fewer minor arguments; repeated slots produce separately indexed arguments; every declared slot has `(M8)`. Section uniqueness compares *all public field names over the fixed base* (`Semantics/Interpretation/Recursor/Section.lean`), and `rawRecCase` uses injectivity of public constructor tags *at a fixed view* (`Case.lean`), never recovering a slot index from its field position.

  Finitary application treats the finite public-field and IH-slot sets independently (provided the chosen slot order agrees across minor telescope, recursion step, and iota RHS).
- **What It Is Needed For Instead:** **Expressiveness and ergonomics of the induction principle** (ensuring every recursive position gets an IH without redundant arguments).

#### View deduplication

- **Why Result A Goes Through Without It:** Product components, motives, minors, and ordered IH arguments are indexed by the view `s : Fin ι.totalSorts`, even if two views share a public carrier or (after motive instantiation) share semantic labels. A major observed by one view component cannot compete with a branch of another component; only public constructor-tag injectivity *within* each view is needed.
- **What It Is Needed For Instead:** **Avoiding redundant motives and minors** in user-facing eliminators.

#### Explicit container-group acyclicity check

- **Why Result A Goes Through Without It:** Shape instantiation only descends to strictly earlier declarations in `E₀`, so chronological lookup already guarantees `η_a.rank < η.rank`. Recursive calls may cycle freely *between views of the same block*; the simultaneous least fixed point handles those cycles. (Termination of a kernel's view-discovery algorithm is outside Result A.)
- **What It Is Needed For Instead:** **Ordering auxiliary-view discovery** during temporary-block construction when multiple views of one declaration reference each other.

#### Post-hoc typechecking of generated recursors and computation rules

- **Why Result A Goes Through Without It:** For canonical syntax, Lemma 3.3(2–3) directly derives formation of `recrTele`, `auxIotaType`, `auxIotaLhs`, and `auxIotaRhs` from `(M1)`–`(M8)` (`Typing/Telescope.lean`, `Typing/Inductive.lean`). Conversely, checking only that an arbitrary kernel's generated LHS and RHS have convertible types does not prove Specification B item 3 (identifying them with the canonical operations and field order).
- **What It Is Needed For Instead:** **Defense-in-depth** in kernels that construct recursors/rules via a separate generation-and-restoration pass.

**Negative-container example (Result A holds while logical consistency fails):** Let `Neg (X : Type) : Type` be an earlier well-formed inductive with one constructor `mk : (X → False) → Neg X`. Define `B : Type` with one constructor `node : Neg B → B` and one auxiliary view `Neg B` whose constructor `mk` has **zero** IH slots.

This block satisfies `(M1)`–`(M8)` (and `(M9)`–`(M10)`), so all three theorem groups of Result A hold in the extended environment.

Yet defining `pack : (B → False) → B := fun f => B.node (Neg.mk f)` and `unpack : B → (B → False)` by `B`'s eliminator with the constant motive `B → False` on both views, where the `node` minor receives one IH for its `Neg B` field and is `fun _ ih => ih`, and the auxiliary `mk` minor receives none and is `fun f => f`, yields `d : B → False := fun x => unpack x x` and the closed term `d (pack d) : False`.

Thus unrestricted negative containers admit inconsistency while definitional inversion, unique typing, and subject reduction still hold. The example does not show that any particular positivity test is necessary.

---

## 3. Proof of Result A

### 3.1 Reuse Inventory and Explicit Prerequisites

| `metalean` File | Status | Prerequisites Required in Extended Setting and Where Established |
|---|---|---|
| `Level/Quot/{Basic,Relevance,Order}.lean` | **Unchanged** | None; `Level.ext`, `Level.rel`, `Level.le_imax_iff` (`Order.lean`) used in Lemma 1.5 |
| `Syntax/Eq.lean` | **Updated (§1.1)** | Adds `nnested := 0`, `auxSorts := Fin.elim0`; quotient lookup/map unchanged |
| `TypeTheory/Syntactic/*` | **Carried over** | Requires `Defeq.{map,instLevel,substitution,regular}` (Lemma 3.1) for `RawCtx`, `CtxCat`, `Tm`, `Tm.label_eq`, `Tm.map_label`, `Tm.hom_ext` (`Universe.lean`), `Raw.ContextSection` |
| `Semantics/Syntax/Projection.lean` | **Specialized at `N = 0`** | `Tm.proj_ctor_label` (`Projection.lean`) requires `IsStructure`, which carries `no_nested : ι.nnested = 0` and `projectable` (§1.3) |
| `Semantics/Basis/Shape.lean` | **1-line type update** | `CtorHead.sig : CtorSig head.ι.totalSorts`; all other definitions and `Shape.reindexHom` lemmas unchanged |
| `Semantics/Basis/{Order,Coherence,Universe}.lean` | **Unchanged** | `Shape` constructors and `Shape.le` unchanged |
| `Semantics/Basis/Inductive.lean` | **Extended (§3.3)** | `IsDirectPrimary` guard in polymorphic `projectFields` + child-target `Shape.indProjection`; all basis laws proved in Lemma 3.4 |
| `Semantics/Domain/Inductive/Projection.lean` | **Extended (§3.3)** | `indMap_ctorMap` and `RawValue.indProjection_ctor` adapted to `IsDirectPrimary` guard and proved in Lemma 3.4 |
| `Semantics/Domain/{Constructors,Decoder/*,Inductive/{Decoder,Fields,Structure}}.lean` | **Carried over** | Uses `Shape.indProjection` and `RawValue.indProjection_ctor` from Lemma 3.4; `decodeStruct` only invokes `IsStructure` (`N = 0`) |
| `Semantics/Syntax/Rank.lean` | **Extended (§3.4)** | Purely syntactic rank bounds without `EnvWF`, separately quantified over an independent ceiling `b ≥ η.rank - 1` (Lemma 3.5) |
| `Semantics/Soundness/{Judgment,Context/*,Telescope/*,Rules/{Core,Constant,Function,Quotient},Constructor/Types}.lean` | **Carried over** | Requires `Defeq.{map,instLevel,substitution,regular}` (Lemma 3.1); `Constructor/Types.lean` reads only `params` and `ordinary` from `InductiveBlockWF` (with `TeleWF ... (fun _ => True)`, no `LevelOK`) |
| `Semantics/Soundness/Structure/{Fields,Case,Projection,Evaluation,Reconstruction,Eta}.lean` | **Specialized at `N = 0`** | Every theorem takes `hs : IsStructure s c` (`hs.no_nested : ι.nnested = 0`); `Structure/Projection.lean` uses `hs.recAllowed_field`, and `Structure/Case.lean` derives carrier relevance from `hs.ordinaryLevel_inst_eq_zero_of_eq_zero` |
| `Semantics/Interpretation/{Inductive,Computation,Telescope}.lean` & `Recursor/{Fixpoint,Case,Recovery,Fields,Section}.lean` | **Extended (§3.5)** | Generalized to `ι.SortIdx`; `InductiveWF E η` bundles `EnvWF E₀`; deterministic view data + proof-irrelevant typing witnesses preserve `RawFamily.iSup_eq` collapse (`Interpretation.lean`) |
| `Semantics/Soundness/{Function/Motive,Rules/Inductive,Recursor/{Fields,Case,Typing,Iota}}.lean` & `Semantics/Soundness.lean` | **Substantially extended (§3.6)** | Indexed `DefeqR E K` / `RawSoundR.of_rules` with two-pass `.noRec`-then-`.all` soundness lift (no `EnvSoundAt`/`IndPackage` structures), whole-field lift `σ_F`, `applyBound` IH identities, explicit `extend_admissible`, `SemanticHom` transport for actual IH typings, and `RawTyped.apps` |
| `Semantics/Inversion.lean` & `Metatheory/Injectivity.lean` | **Carried over (§3.7)** | Requires `Defeq.rawSoundness`, `CtxWF.bottom_admissible` (Theorem 3.16), and unchanged type-code equations for `.sort`, `.forallE`, `.ind`, `.quot` |
| `Metatheory/Unique.lean` | **1-line addition (§3.7)** | Requires `Defeq.recr_inv` (Lemma 3.2), Group 1 injectivity, and adds the `auxIota` branch |
| `Metatheory/SubjectReduction.lean` | **Extended (§3.7)** | Adds `WHRed.auxIota_defeq` (Lemma 3.17), generalizes `Frame.recr` and `WHRed.klike_defeq`, adds Corollary 2.10 |

### 3.2 Syntactic Metatheory and Canonical IH Identities

**Lemma 3.1 (Structural closure of `Defeq` and `K`-restricted derivations).** `Defeq.map` (`Typing/Map.lean`), `Defeq.instLevel` (`Typing/InstLevel.lean`), `Defeq.substitution` / `wk` / `wkFrom` / `inst_congr` / `snocConv` (`Typing/Substitution.lean`), and `Defeq.regular` (`Typing/Defs.lean`) hold for the extended `Defeq`. Moreover:

1. For **any** head-rule subset `K`, `instLevel`, `wk`, `wkFrom`, `substitution` (when the substitution images and any domain-formation derivations under binders are in `K`), and `snocConv` (`Typing/Substitution.lean`) preserve `K`.
2. For any **quotient-regular** head-rule subset `K` (`quotMkDF(Q) ∈ K → quotDF(Q) ∈ K` for every quotient head `Q`), **`Defeq.regular`** (`Typing/Defs.lean`) and **`Defeq.inst_congr`** (`Typing/Substitution.lean`, which invokes `Defeq.regular`) preserve `K`.
3. Every `DefeqNoRec (E₀.snoc (.inductive I))` derivation maps into `Defeq E₂` along any genuine prefix `pre₀ : (E₀.snoc (.inductive I)).as ⟶ E₂.as`.

*Proof.* In `Defeq.map`, `recrDF` and `auxIota` commute `auxParams`, `allIndexType`, `motiveType`, `caseFnType`, `auxIotaLhs`, `auxIotaRhs`, and `auxIotaType` with `pre.sigs` using `Env.get_map` (`Syntax/Env.lean`) and Lemma 1.2(4) (`instSelf` naturality), while `RecAllowed` is preserved by `Inductive.recAllowed_map` (`Syntax/Inductive/LargeElimination.lean`).

In `Defeq.instLevel`, `RecAllowed` is preserved by `RecAllowed.instL` (`LargeElimination.lean`), and `auxParams`/`auxLevels`/`RecField.indices` commute with `instL` by Lemma 1.1(3). In `Defeq.substitution` (`substOf`), `recrDF` and `auxIota` commute with `subst` by Lemma 1.1(4) (`mapHead_subst` is total) and `Expr.applyBound_subst` (`Syntax/Substitution.lean`).

None of `instLevel`, `wk`, `wkFrom`, `substitution`, or `snocConv` introduces a new head rule, proving (1). For (2), inspect every branch of `Defeq.regular` (`Typing/Defs.lean`): `auxIota` carries `htype : E[Γ] ⊢ auxIotaType ... : .sort u` directly, returning `⟨_, htype⟩` identically to `iota`; every other branch uses a premise, a core rule, or an IH, **except** `quotMkDF` (`Typing/Defs.lean`), which introduces `quotDF` at the same quotient head `Q`!

Hence quotient-regularity (`quotMkDF(Q) ∈ K → quotDF(Q) ∈ K`) is exactly what is needed for `Defeq.regular`—and therefore `Defeq.inst_congr` (`Typing/Substitution.lean`, needed by `Ctx.pi_applyFamily` at `Typing/Telescope.lean`)—to preserve `K`. (3) follows by embedding `DefeqNoRec` into `Defeq (E₀.snoc (.inductive I))` and applying `Defeq.map pre₀`. $\square$

**Lemma 3.2 (Syntactic inversion for `ctor` and extended `recr`).** `Defeq.ctor_inv` (`Typing/Inversion.lean`) holds with updated `recursiveFieldExpr`, and `Defeq.recr_inv` holds for all `s : Fin ι.totalSorts`: if `E[Γ] ⊢ .recr η s ls l ps ms mins is maj : t`, then there exist `ps'`, `ms'`, `mins'`, `is'`, `maj'` satisfying all premises of `Defeq.recrDF` together with `E[Γ] ⊢ t ≡ motiveResult (ms' s) is' maj' typ`.

*Proof.* Follow the mutual contextual/rigidity induction of `Typing/Inversion.lean` tracking both endpoints of `E[Γ] ⊢ e₁ ≡ e₂ : t`: `symm` swaps, `trans` chains via `ih₁`/`ih₂`, `defeqDF` chains `TypeEq`, `recrDF` gives the witnesses directly, and every computational rule (including `auxIota`) carries explicit typing premises for both `hlhs` and `hrhs`, so the IH discharges whichever endpoint is `.recr ...`. $\square$

**Lemma 3.3 (Auxiliary parameter, telescope, and `auxIota` formation lemmas).** Let `E : Env ζ`, `η : Head ζ (.inductive ι)`, and `hB : InductiveWF E η` (which bundles `EnvWF E₀`, hence gives `hB_a : InductiveWF E η_a` for every `a : Fin ι.nnested` with `aux := (E.get η).block.auxSorts a`, `η_a := aux.head`, `s_a := aux.sort`, `I := (E.get η).block`). Then:

1. (`InductiveWF.auxParams_congr`) If `E[Γ] ⊢ ok` and `hps : ∀ p, E[Γ] ⊢ ps₁ p ≡ ps₂ p : I.paramType ls ps₁ p`, then for all `a` and `q`, `E[Γ] ⊢ auxParams I η a ls ps₁ q ≡ auxParams I η a ls ps₂ q : (E.get η_a).block.paramType (auxLevels I a ls) (auxParams I η a ls ps₁) q`.
2. (`InductiveWF.motiveTele`, `motiveType_congr`, `caseFnType_congr`, `caseFnType_conv`, `recrTele`, `genericIH_hasType`) All telescope congruence and formation lemmas of `Typing/Inductive.lean` hold for all `s : Fin ι.totalSorts` and `c : Fin (ι.allNctors s)` (replacing `Ctor.wfOrdinaryTeleAux`/`CtorWF.ordinaryTeleAux` with `TeleWF ... (fun _ => True)` via `(M3)`), and for every `f : Fin (ι.allCtorNIhs s c)`, the generic IH term `generic_ih` has syntactic typing `E[allCtorFields] ⊢ generic_ih : allIhType` (proved purely syntactically, without semantic soundness).
3. (`InductiveWF.auxIotaType_isType`, `auxIotaLhs_hasType`, `auxIotaRhs_hasType`) Given `hB`, `hallowed : I.RecAllowed ls u`, `hΓ : E[Γ] ⊢ ok`, reflexive typings `hps`, `hms`, `hmins`, and container field typings `hfields`, `hrecFields` at `auxLevels I a ls` and `auxParams I η a ls ps`, derive all three remaining premises of `Defeq.auxIota`:
   - `E[Γ] ⊢ auxIotaType E η ls ps ms a c fds recFds : .sort u`;
   - `E[Γ] ⊢ auxIotaLhs E η ls u ps ms mins a c fds recFds : auxIotaType E η ls ps ms a c fds recFds`;
   - `E[Γ] ⊢ auxIotaRhs E η ls u ps ms mins a c fds recFds : auxIotaType E η ls ps ms a c fds recFds`.

*Proof.* (1) Unpack `pre₀ : (E₀.snoc (.inductive I₀)).as ⟶ E.as` from `hB`, embed `(M7)` into `Defeq E` via Lemma 3.1 (`Defeq.map pre₀`), instantiate at `ls` (`Defeq.instLevel ls`), rewrite via Lemma 1.2(3), and apply `TeleWF.substitution_congr` (`Typing/Telescope.lean`) with `hB.params.instLevel ls` and `Inductive.paramSubstEq hps`.

(2) In `motiveTele`, `motiveType_congr`, and `recrTele` (`Typing/Inductive.lean`), use **`viewLevel E η ls s`** (each view's own instantiated public result level, i.e., `I.level{ls}` on primary `s₀ < M` and `(E.get aux.head).block.level{auxLevels I a ls}` on auxiliary `M + a`) as the sort witness for the final major binder in `motiveTele` (since `TeleWF ... (fun _ => True)` places no constraint on the binder universe and the motive result lands in `l` regardless of the carrier universe!).

Likewise, `motiveResult_congr` (`Typing/Inductive.lean`) consumes only the selected motive equality `hms s`, without requiring motives for unrelated sorts of an older mutual container block. For primary `s₀ < M`, `RecFieldWF.ihType` and `ihType_congr` use `(M4)` (embedded via `pre₀` and Lemma 1.2(3)) together with (1) and `hB_a.indexType_congr` when `target = M + a`.

For auxiliary `M + a`: `allIndexTele` and `motiveTele` are `η_a`'s at `auxParams`, so `motiveType_congr` follows from `hB_a.motiveType_congr` and (1). For `allFieldTele`, `((E.get η_a).block.ctors s_a c').fieldTele` at `auxParams` is well-formed by `hB_a.ctors s_a c'` and (1).

Form the whole-field substitution `σ_all := Fin.append (Fin.append ps_f fds_f) recFds_f` into `Γ_F = (I.params ++ Δ_F){ls}`;

for each `f : Fin asig.nIhs` (`j := asig.ihFieldPos f`, `k := asig.ihArity f`, `t := asig.ihTarget f`), substitute `σ_all` into the embedded `TypeEq_nr` chain `hconv_f` from `(M8)` to convert `.var (fieldVar j)` from `fieldTy j` to `Ctx.pi (sortType E η t ...) Δ_f`, apply `Ctx.pi_applyBound` (`Typing/Telescope.lean`) to obtain `(.var (fieldVar j)).applyBound k : sortType E η t ...`, and apply `motiveResult_congr` and `Ctx.pi_isType` (`Typing/Telescope.lean`) to obtain `AuxCtor.ihType : .sort u_f` and `ihType_congr`.

`caseType_congr` uses `Defeq.ctorDF` on `η_a` at `auxParams`; `caseFnType_congr` and `recrTele` follow `Typing/Inductive.lean` with `viewLevel`. For `genericIH_hasType` (which supplies the syntactic label needed to define `CtorSection.ihName` in §3.5), apply `Defeq.recrDF` in `allCtorFieldTarget` to the weakened parameters, motives, minors, `fieldIndices f`, and `(.var (fieldVar j)).applyBound k : sortType E η t ...`, then abstract over `Δ_f` via `Ctx.lam_congr`.

(3) Using (1) and `hB_a`, form `htargetIdx` (`hB_a.targetIndex_hasType` at `auxParams`, `hfields`) and `hctor : E[Γ] ⊢ .ctor η_a s_a c' (auxLevels ...) (auxParams ...) fds recFds : sortType E η (M + a) ls ps targetIdx` (`Defeq.ctorDF` on `η_a`). Applying `hms (M + a)` via `motiveResult_congr` (`Typing/Inductive.lean`) derives `auxIotaType : .sort u`.

Applying `Defeq.recrDF` with `hallowed`, `hps`, `hms`, `hmins`, `htargetIdx`, and `hctor` derives `auxIotaLhs : auxIotaType`.

For `auxIotaRhs : auxIotaType`, follow `Typing/Inductive.lean`: start from `hmins (M + a) c : caseFnType` and apply `Ctx.pi_applyFamily` (`Typing/Telescope.lean`) successively to `fds`, `recFds`, and `auxIotaIHs`, supplying at each step the formation of the remaining codomain via `Ctx.pi_isType` (`Typing/Telescope.lean`) and substitution into `caseTele`/`caseType` from (2).

Each `auxIotaIH f` is typed at `auxIHTypeWith ... f` by substituting `σ_all := Fin.append (Fin.append ps fds) recFds` into the embedded `TypeEq_nr` chain `hconv_f` to convert `r_f := (Fin.append fds recFds) j` to `Ctx.pi (sortType E η t ...) Δ_f`, applying `Ctx.pi_applyBound` to get `r_f.applyBound k : sortType E η t ...`, applying `Defeq.recrDF` with `hallowed` and the weakened `ps`/`ms`/`mins`, and abstracting over `Δ_f` via `Ctx.lam_congr`. $\square$

**Lemma 3.3b (Specialization naturality and exact IH term/type/label identities).** Let `hB : InductiveWF E η`, `a : Fin ι.nnested`, `c : Fin (ι.auxNctors a)` (`n_o := asig.ctorNfields`, `n_r := asig.ctorNrecFields`, `arity := n_o + n_r`).

Work over a base context `Γ₁` with `ps`, `ms`, `mins`, and let `σ : Γ₂.as ⟶ Γ₁.as` satisfy `hps : ∀ p, (ps p).subst σ.subst = ps₂ p`, `hms`, `hmins`.

Given an instance `fds : Fin n_o → Expr ζ ℓ Γ₂.as.len`, `recFds : Fin n_r → Expr ζ ℓ Γ₂.as.len`, set `fieldsSubst := Fin.append (Fin.append σ.subst fds) recFds : Subst ζ ℓ (Γ₁.as.len + arity) Γ₂.as.len` and `fieldsHom : Γ₂.as ⟶ (CtxCat.allCtorFields h₁ (M + a) c).as`, and let `σ_F` be the variable-lift substitution sending `p.castAdd arity ↦ (ps p).wkN arity` and `Fin.natAdd ι.nparams i ↦ .var (Fin.natAdd Γ₁.as.len i)` (constructed semantically in Lemma 3.9 below). Then:

1. *(Specialization naturality)* `∀ q, (auxParams I η a ls ps q).subst σ.subst = auxParams I η a ls ps₂ q`, and `(sortType E η s ls ps is).subst σ.subst = sortType E η s ls ps₂ (fun i => (is i).subst σ.subst)` for every `s : Fin ι.totalSorts`.
2. *(Whole-field composition)* `σ_F.subst.comp fieldsSubst = Fin.append (Fin.append ps₂ fds) recFds`.
3. *(Exact IH term and type substitution)* For every `f : Fin asig.nIhs` (`j := asig.ihFieldPos f`, `k := asig.ihArity f`, `t := asig.ihTarget f`), writing `G_f := generic_ih h₁ (M + a) c ms_wk mins_wk f` and `H_f := allIhType E η ls ps ms (M + a) c f`:
   $$G_f.\mathrm{subst}\;\mathrm{fieldsSubst} = \mathsf{auxIotaIH}\;E\;\eta\;ls\;l\;ps_2\;ms_2\;mins_2\;a\;c\;fds\;recFds\;f,$$
   $$H_f.\mathrm{subst}\;\mathrm{fieldsSubst} = \mathsf{auxIHTypeWith}\;E\;\eta\;ls\;ms_2\;ps_2\;a\;c\;fds\;recFds\;f.$$
4. *(IH label identity)* Pulling back the syntactic label of `G_f : H_f` (from Lemma 3.3(2)'s `genericIH_hasType`) along `fieldsHom` yields `(inst.section ...).ihName f = inst.auxIHName h₂ f` in `Tm_ Γ₂`.

*Proof.* (1) `((aux.params q).instSelf η{ls}.subst ps).subst σ.subst = ((aux.params q).instSelf η{ls}).subst (fun p => (ps p).subst σ.subst) = auxParams I η a ls ps₂ q` by `Expr.subst_subst` and `hps`; `sortType` follows immediately on both primary and auxiliary branches.

(2) Inspect each summand of `v : Fin (ι.nparams + n_o + n_r)`: on `p.castAdd arity`, `((ps p).wkN arity).subst (Fin.append (Fin.append σ.subst fds) recFds) = (ps p).subst σ.subst = ps₂ p` by `Expr.wkN_subst_append` and `hps`; on `Fin.natAdd ι.nparams (left f_o)` it evaluates to `fds f_o`; on `Fin.natAdd ι.nparams (right f_r)` it evaluates to `recFds f_r`.

(3) Let `σ_all₂ := Fin.append (Fin.append ps₂ fds) recFds` and `fieldsSubst_k := fieldsSubst.liftN k`.

Push `subst fieldsSubst` through `Ctx.lam` and `Ctx.pi` (`Syntax/Substitution.lean`): the telescope substitutes by `Ctx.substN_substN` and (2) to `Ctx.substN σ_all₂ k ((ac.ihTele f).instSelf η){ls}`; each index substitutes by `Expr.subst_subst` and `Subst.liftN_comp` to `((ac.ihIndices f i).instSelf η){ls}.subst (σ_all₂.liftN k)`;

outer weakened `ps`/`ms`/`mins` substitute via `Subst.liftN_castAdd`, `Expr.wkN_subst_append`, and `hps`/`hms`/`hmins` to `(ps₂ p).wkN k`, `(ms₂ t').wkN k`, `(mins₂ t' c₁).wkN k`; and the applied major substitutes by `Expr.applyBound_subst` (`Syntax/Substitution.lean`):
$$((.\mathrm{var}\;(\mathrm{fieldVar}\;j)).\mathrm{applyBound}\;k).\mathrm{subst}\;(\mathrm{fieldsSubst.liftN}\;k) = ((.\mathrm{var}\;(\mathrm{fieldVar}\;j)).\mathrm{subst}\;\mathrm{fieldsSubst}).\mathrm{applyBound}\;k = ((\mathsf{Fin.append}\;fds\;recFds)\;j).\mathrm{applyBound}\;k,$$
matching `r_f.applyBound k` literally. (4) By `Tm.map_label` (`TypeTheory/Syntactic/Universe.lean`), pulling back `Tm.label _ genericIH_hasType` along `fieldsHom` equals `Tm.label Γ₂.as (genericIH_hasType.substitution fieldsHom.typed)`, whose term and type are `auxIotaIH ... f` and `auxIHTypeWith ... f` by (3); if a converted representative type is used, apply `Tm.label_eq` (`Universe.lean`). This uses only syntactic substitution and `Tm.map_label`, with no semantic soundness or uniqueness of typing. $\square$

### 3.3 Inductive Projection Decoder

In `Semantics/Basis/Inductive.lean`, we retain the polymorphic carrier `{α : Type*}` and field callback, guarding projection by `IsDirectPrimary`:

```lean
def CtorHead.IsDirectPrimary (head : CtorHead ζ) (f : Fin head.sig.nrecFields) : Prop :=
  head.sig.recursiveArity f = 0 ∧ (head.sig.recursiveTarget f).val < head.ι.nsorts

instance (head : CtorHead ζ) (f : Fin head.sig.nrecFields) : Decidable (head.IsDirectPrimary f) :=
  inferInstanceAs (Decidable (_ ∧ _))

def CtorHead.projectFields (head : CtorHead ζ) {α : Type*} (fields : Fin head.arity → α)
    (project : (f : Fin head.sig.nrecFields) → head.IsDirectPrimary f → α) :
    Fin head.arity → α :=
  Fin.append (fun f => fields (f.castAdd head.sig.nrecFields)) fun f =>
    if h : head.IsDirectPrimary f then project f h
    else fields (Fin.natAdd head.sig.nfields f)

def Shape.indProjection (target : IndHead ζ) : Shape Γ → Shape Γ
  | .ctor head names fields =>
    if head.toIndHead = target then
      .ctor head names (head.projectFields fields fun f h =>
        indProjection ⟨head.η, ⟨(head.sig.recursiveTarget f).val, h.2⟩⟩
          (fields (Fin.natAdd head.sig.nfields f)))
    else .bot
  | _ => .bot
```

On a direct primary recursive field `f` (including cross-sort fields such as `A.into : B → A` in a mutual block), `h : head.IsDirectPrimary f` provides `h.2 : (head.sig.recursiveTarget f).val < head.ι.nsorts` to form the child `IndHead` `⟨head.η, ⟨(head.sig.recursiveTarget f).val, h.2⟩⟩`, while on every positive-arity or auxiliary-targeted field (`(head.sig.recursiveTarget f).val ≥ head.ι.nsorts`), `projectFields` copies `fields (Fin.natAdd head.sig.nfields f)` unchanged.

**Lemma 3.4 (Basis and domain projection laws).** With the definitions above, all laws of `Semantics/Basis/Inductive.lean` and `Semantics/Domain/Inductive/Projection.lean` hold:

1. `projectFields_castAdd`: `head.projectFields fields project (f.castAdd _) = fields (f.castAdd _)`.
2. `projectFields_natAdd`: `head.projectFields fields project (Fin.natAdd _ f) = if h : head.IsDirectPrimary f then project f h else fields (Fin.natAdd _ f)`.
3. `projectFields_rel₂`, `projectFields_self`, and `projectFields_rel`: if `∀ i, R (fields i) (fields' i)` and `∀ f (h : head.IsDirectPrimary f), R (project f h) (project' f h)`, then `∀ i, R (head.projectFields fields project i) (head.projectFields fields' project' i)`.
4. `Basis.IsBottom.indProjection`, `Shape.indProjection_le`, `Shape.indProjection_mono`, `Shape.indProjection_idempotent`, `Shape.indProjection_map`, and `Shape.IsCoherent.indProjection` (`Semantics/Basis/Inductive.lean`).
5. `indMap_ctorMap` and `RawValue.indProjection_ctor` (`Semantics/Domain/Inductive/Projection.lean`):
   $$\mathsf{RawValue.indProjection}\;head.\mathrm{toIndHead}\;(\mathsf{ctor}\;head\;names\;Xs) = \mathsf{ctor}\;head\;names\;\bigl(head.\mathrm{projectFields}\;Xs\;(\lambda f\;h.\;\mathsf{indProjection}\;\langle head.\eta, \langle(head.\mathrm{sig.recursiveTarget}\;f).\mathrm{val}, h.2\rangle\rangle\;(Xs\;(\mathsf{Fin.natAdd}\;\_\;f)))\bigr).$$

*Proof.* (1)–(3) follow from `Fin.append_left`/`Fin.append_right` and `split_ifs` on `head.IsDirectPrimary f`.

(4) Every proof in `Semantics/Basis/Inductive.lean` inducts on `a` (or `ha`) with the target `IndHead` universally quantified and applies `projectFields_rel`/`projectFields_rel₂`: on `right f` when `h : head.IsDirectPrimary f`, the IH applies directly at the child target `⟨head.η, ⟨(head.sig.recursiveTarget f).val, h.2⟩⟩` (for `indProjection_idempotent`, inner and outer `projectFields_natAdd` both hit `h` and collapse by the child IH; when `¬ h`, both sides equal `fields (Fin.natAdd _ f)`).

(5) `indMap_ctorMap` follows from `Subtype.ext` and `projectFields_rel₂`.

For `RawValue.indProjection_ctor`, the forward inclusion sends each guarded child witness into its projected ideal via `projectFields_rel₂` and `indMap_ctorMap`; the reverse inclusion chooses a preimage child witness `(mem_indProjection _ _ _ _).mp` on each guarded field (`h : head.IsDirectPrimary f`) and the observed field itself on each copied field (`¬ h`), then assembles all choices via `Fin.append` identically to `Projection.lean`. $\square$

### 3.4 Purely Syntactic Rank Bounds Without `EnvWF` (Independent-Ceiling Induction)

Because `rawInterpret` (`Semantics/Interpretation.lean`) is defined for an **arbitrary raw environment `E : Env ζ` with no `EnvWF` hypothesis**, all termination bounds in `Semantics/Syntax/Rank.lean` and `Semantics/Interpretation/Recursor/Fixpoint.lean` are proved purely syntactically from predecessor scoping, the stored `NoSelfCtorRecr` fields in `RecField`/`AuxSort`/`AuxCtor`, and the structure of `Env`.

Crucially, `Inductive.headRank` measures only the `ζ`-scoped primary data (`params`, `indices`, `ordinary`, `targetIndices`, `RecField.tele`), so `Env.get_block_headRank_lt` (`Rank.lean`) and `Expr.measure_ind_ctorTypeFn` (`Interpretation/Inductive.lean`) remain strictly `< η.rank - 1`.

When unfolding an earlier container `η_a = aux.head` at `auxParams` (whose rank is bounded by `η.rank - 1`, which may exceed `η_a.rank - 1`), the strong induction on `η.rank` quantifies over an **independent ceiling `b : Nat` satisfying `η.rank - 1 ≤ b`**, with **separately quantified clauses** so sorts with no constructors and constructors with no IH slots are covered without requiring inhabitance (`Semantics/Syntax/Rank.lean`, `Fixpoint.lean`).

**Lemma 3.5 (Purely syntactic head-rank bounds without `EnvWF`).** Let `E : Env ζ` be any raw environment and `η : Head ζ (.inductive ι)`.

1. (`Expr.headRank_mapHead_le`) For any `r : HeadRen ζ₁ ζ₂` and `B : Nat`, if `∀ {sig} (x : Head ζ₁ sig), (r x).rank ≤ B`, then `(e.mapHead r).headRank ≤ B` for every `e : Expr ζ₁ ℓ n`. Moreover, if `e : Expr (ζ₀.snoc (.inductive ι)) ℓ n` satisfies `NoSelfCtorRecr e`, `∀ {sig} (x : Head ζ₀ sig), (r x).rank ≤ 2 * ζ₀.length`, and `η.rank = 2 * ζ₀.length + 2`, then `(e.mapHead (r.install η)).headRank ≤ η.rank - 1`.
2. (`Env.get_block_aux_headRank_le`) For every raw `E : Env ζ` and `η : Head ζ (.inductive ι)`: `(E.get η).block.headRank < η.rank - 1`; for every primary `s₀, c`, recursive field `fd`, and `i`, `((fd.indices i).instSelf η).headRank ≤ η.rank - 1`; and for every `a : Fin ι.nnested` with `aux := (E.get η).block.auxSorts a`, we have `aux.head.rank < η.rank - 1`, `∀ q, ((aux.params q).instSelf η).headRank ≤ η.rank - 1`, and `∀ c f, (((aux.ctors c).ihTele f).instSelf η).headRank ≤ η.rank - 1 ∧ ∀ i, (((aux.ctors c).ihIndices f i).instSelf η).headRank ≤ η.rank - 1`.
3. (`allTele_headRank_le_ceiling`, separately quantified clauses) For every `η : Head ζ (.inductive ι)`, every independent ceiling `b : Nat` with `η.rank - 1 ≤ b`, and every `ls : Fin ι.nlevels → Level ℓ`, the following three clauses hold simultaneously:
   - *(a) Per sort `s : Fin ι.totalSorts` (covering empty sorts with `allNctors s = 0`):* for every `ps` with `∀ p, (ps p).headRank ≤ b`, `(allIndexTele E η ls s ps).headRank ≤ b`, `(motiveTele E η ls ps s).headRank ≤ b`, and `(motiveType E η ls ps l s).headRank ≤ b`; and (at variable parameters/motives/minors) `((E.get η).block.recrTele E η s ls l).headRank ≤ b`.
   - *(b) Per constructor `s : Fin ι.totalSorts`, `c : Fin (ι.allNctors s)` (covering constructors with `allCtorNIhs s c = 0`, such as `List.nil`):* for every `ps` with `∀ p, (ps p).headRank ≤ b` and `fds` with `∀ f, (fds f).headRank ≤ b`, `(allFieldTele E η ls ps s c).headRank ≤ b` and for every return index `i : Fin (ι.allNindices s)`, `(allTargetIndex E η ls ps fds s c i).headRank ≤ b`; and for every `ms` with `∀ t, (ms t).headRank ≤ b`, `(caseType E η ls ps ms s c).headRank ≤ b`, `(caseTele E η ls ps ms s c).headRank ≤ b`, and `(caseFnType E η ls ps ms s c).headRank ≤ b`.
- *(c) Per IH slot `s : Fin ι.totalSorts`, `c : Fin (ι.allNctors s)`, `f : Fin (ι.allCtorNIhs s c)`:* for every `ps` with `∀ p, (ps p).headRank ≤ b`, the slot's raw IH telescope and, for every `i : Fin (ι.allNindices (ι.allCtorIhTarget s c f))`, its raw index expression, instantiated at `E`, `η`, `ls`, `ps` and the public field variables, have `headRank ≤ b`.

These are the expressions that `allFieldTelescope h s c f` and `fieldIndices h s c f i` denote for a typed `h`; part (4) specializes to such an `h`.
4. (`Fixpoint` specialization at `b := η.rank - 1`, separately quantified) Specializing (3) to `b := η.rank - 1` and applying `Head.lt_rank_of_le` (`Rank.lean`) gives:
   - for every `s : Fin ι.totalSorts`: `(recrTele ... s).headRank < η.rank` and `(recrBody ... s).headRank < η.rank` (since `recrBody` is a motive variable applied to index and major variables, rank `0 < η.rank`, `Fixpoint.lean`);
   - for every `s : Fin ι.totalSorts` and `c : Fin (ι.allNctors s)`: `(allFieldTele ... s c).headRank < η.rank`;
   - for every `s`, `c`, `f : Fin (ι.allCtorNIhs s c)`: `(allFieldTelescope ... s c f).headRank < η.rank` and for every `v : Fin (ι.allRecrEnd (ι.allCtorIhTarget s c f))`, `(ihSubst hd s c f v).headRank < η.rank`.

*Proof.* (1) Structural induction on `e`: for the second claim, `.ctor Head.here` and `.recr Head.here` are excluded by `NoSelfCtorRecr e`; `.ind Head.here` contributes `η.rank - 1`; every `.there x` contributes at most `(r x).rank ≤ 2 * ζ₀.length < 2 * ζ₀.length + 1 = η.rank - 1`; all other constructors take `max` of IHs.

(2) Induction on `E` (`Rank.lean`, no `EnvWF`). In `snoc E₀ (.inductive I₀)` at `η = .here`, `η.rank = 2 * ζ₀.length + 2` and `E.get .here = (.inductive I₀).map (.step .refl)`.

Every `x : Head ζ₀ sig` has `(x.map (.step .refl)).rank = x.rank ≤ 2 * ζ₀.length < η.rank - 1` (`Rank.lean`), giving `aux.head.rank < η.rank - 1`; and for every stored `e` carrying `NoSelfCtorRecr` (`fd.indices`, `aux.params`, `ihTele`, `ihIndices`), `(e.mapHead ((.step .refl).toHeadRen.liftSelf _)).instSelf .here = e.mapHead ((.step .refl).toHeadRen.install .here)` has `headRank ≤ η.rank - 1` by (1).

At `η = .there η'`, `Head.rank_map` preserves all ranks under `.step .refl` and Lemma 1.2(4) commutes `instSelf` with `.step .refl`, closing by IH.

(3) Prove the conjunction of (a), (b), and (c) simultaneously by **strong induction on `η.rank`**, universally quantified over `b` (with `η.rank - 1 ≤ b`) and `ls`:

- For every `a : Fin ι.nnested` and `ps` with `∀ p, (ps p).headRank ≤ b`, `((aux.params q).instSelf η).headRank ≤ η.rank - 1 ≤ b` by (2), so `(auxParams I η a ls ps q).headRank ≤ b` by `Expr.headRank_instL` and `Expr.headRank_subst_le` (`Rank.lean`).
- For the earlier container `η_a = aux.head`, (2) gives `η_a.rank < η.rank - 1 < η.rank` (strict decrease!) and `η_a.rank - 1 < η.rank - 1 ≤ b` (so `η_a.rank - 1 ≤ b` holds for the **same** ceiling `b`). Because `auxParams` has `headRank ≤ b`, the strong IH at `(η_a, b)` applies directly to `η_a` at `auxParams`—even when `η_a` is itself an earlier nested inductive—giving `≤ b` for `η_a`'s `indexTele`, `motiveTele`, `fieldTele`, and `targetIndex` (clauses (a) and (b) at `(η_a, b)`).
- Every primary former `.ind η s₀ ...` and primary constructor `.ctor η s₀ c ...` contributes `η.rank - 1 ≤ b` (`Rank.lean`), and every container `.ind η_a ...` / `.ctor η_a ...` contributes `η_a.rank - 1 ≤ b`.

  Substituting bounded `ps`, `fds`, `ms`, and rank-`0` variables into `I`'s primary templates (rank `< η.rank - 1 ≤ b`, including primary `targetIndices`) and `fd.indices`/`ihTele`/`ihIndices` (rank `≤ η.rank - 1 ≤ b` by (2)) stays `≤ b` by `Ctx.headRank_substN_le` and `Expr.headRank_subst_le` (`Rank.lean`), and `Expr.applyBound` preserves `≤ b`.

  This establishes clauses (c), then (b) (using (c) on each `f : Fin (ι.allCtorNIhs s c)` to bound `allIhTele`, vacuously when `allCtorNIhs s c = 0`), then (a) (using (b) on each `c : Fin (ι.allNctors s)` to bound the case binders of `recrTele`, vacuously when `allNctors s = 0`).

(4) Specializing (3) to `b := η.rank - 1` with rank-`0` variables gives `≤ η.rank - 1 < η.rank` by `Head.lt_rank_of_le`. For `ihSubst_headRank_lt` (`Fixpoint.lean`): `param p`, `motive t`, and `case t c₁` are variables (rank `0 < η.rank`); `index i` is `fieldIndices h s c f i` (bounded by `< η.rank` from (3c)); and `major` is `(.var (fieldVar j)).applyBound k`, which has rank `0 < η.rank` by `Expr.headRank_applyBound` and `Expr.headRank_var_le`. $\square$

Thus `rawInterpret` terminates on all raw environments `E : Env ζ` with the exact same well-founded measure `(headRank, size)`.

### 3.5 Unified Recursor Semantics: `RecDecl`, Collapse, Observations, Continuity, and Recovery

We generalize `RecDecl`, `RecData`, `RecTyping`, `CtorSection`, `rawRecCase`, `recoverMajor`, and `recursorWith` (`Semantics/Interpretation/{Inductive,Recursor/*}.lean`) to `s : Fin ι.totalSorts`:

#### Unified `RecDecl`, `RecData`, `RecTyping` in raw `E`

Same fields with `s : Fin ι.totalSorts`, `RecAllowed ls l`, `ms` over `Fin ι.totalSorts`, `mins` over `allNctors`, `is` over `allNindices s`, and `major` typed at `sortType E η s ls ps is`.

Because `InductiveWF E η` (`(M10)`) bundles `EnvWF E₀` for the genuine declaring prefix, `h.block : InductiveWF E η` supplies `hB_a : InductiveWF E η_a` for every `a : Fin ι.nnested` in any raw environment `E`, allowing `RecData.auxIndData a : IndData Γ₁ aux.head (auxLevels I a ls) (auxParams I η a ls ps)` to be constructed cleanly without requiring ambient `EnvWF E`.
#### Typed-union collapse in `rawInterpret` (`Semantics/Interpretation.lean`)

The view data (`AuxSort`, `AuxCtor`, `auxLevels`, `auxParams`, `ihFieldPos`, `ihArity`, `ihTarget`, `ihTele`, `ihIndices`) are stored deterministically inside `(E.get η).block`, and `InductiveWF E η` (together with `RecAllowed ls l` and `Defeq` typing derivations) lives in `Prop`.

Consequently, any two `RecTyping` witnesses for the same `.recr η s ls l ps ms mins is maj` yield identical `RecDecl` parameters, identical `CtxCat.recr`, identical `allCtorHead s c`, and identical `Tm` labels (`Tm.label` is proof-irrelevant by `TypeTheory/Syntactic/Universe.lean`), so `RawFamily.iSup_eq` (`Semantics/Interpretation.lean`) collapses the typed supremum in `rawInterpret` to the single evaluation of any typing witness `h`.
#### Per-view constructor-tag injection and `CtxCat.allCtorFields`

For a fixed view `s : Fin ι.totalSorts`, define `allCtorHead s : Fin (ι.allNctors s) → CtorHead ζ` by `c ↦ ⟨η, s₀, c⟩` on primary `s = Fin.castAdd N s₀` and `c ↦ ⟨aux.head, aux.sort, c.cast aux.nctors_eq.symm⟩` on auxiliary `s = Fin.natAdd M a`. **`allCtorHead s` is injective for every fixed `s`**: on primary `s₀`, `c₁ = c₂` directly; on auxiliary `M + a`, `c₁.cast aux.nctors_eq.symm = c₂.cast aux.nctors_eq.symm → c₁ = c₂` by `Fin.cast_inj`.

Define `CtxCat.allCtorFields h s c` as `CtxCat.ctorFields h.toIndData s₀ c` on primary `s₀` and `CtxCat.ctorFields (h.auxIndData a) aux.sort (c.cast aux.nctors_eq.symm)` on auxiliary `M + a`. By `aux.ctorArity_eq c`, `(allCtorHead s c).arity = ι.allCtorArity s c`.
#### Unified `CtorSection` (`Section.lean`)

A section `sect : CtorSection h s c σ` is a morphism `hom : Γ₂ ⟶ CtxCat.allCtorFields h s c` lifting `σ` on base variables. Its `names : Fin (allCtorHead s c).arity → Tm_ Γ₂` pulls back all `n_o + n_r` public field variables; its `ihName : Fin (ι.allCtorNIhs s c) → Tm_ Γ₂` pulls back the syntactic generic IH label `Tm.label _ (genericIH_hasType h s c f)` constructed purely syntactically in Lemma 3.3(2).

Because `hom` targets `CtxCat.allCtorFields`, `CtorSection.eq_of_names_eq` (`Section.lean`) holds by `Tm.hom_ext` (`Universe.lean`). Define `AllIsStructure E η s c : Prop` to be `(E.get η).block.IsStructure s₀ c` on primary `s₀` and `(E.get aux.head).block.IsStructure aux.sort (c.cast aux.nctors_eq.symm)` on auxiliary `M + a`.

When `hstruct : AllIsStructure E η s c`, `CtorSection.ofMajor`, `ProjectsFrom`, and `eq_of_projectsFrom` (`Section.lean`) use `projHom` of `h.toIndData` (primary) or `h.auxIndData a` (auxiliary), and **`AllIsStructure.ctor_unique`** holds: if `hstruct : AllIsStructure E η s c₁`, then every `c₂ : Fin (ι.allNctors s)` equals `c₁` (via `hstruct.ctor_unique` and `Fin.cast_inj` on auxiliary sorts).
#### Generalized `rawRecCase` (`Case.lean`)

Replaces `(E.get η).block.IsStructure s c` with `AllIsStructure E η s c` and `⟨η, s, c⟩` with `allCtorHead s c`. When `ι.allNctors s = 0`, `rawRecCase` is vacuously `⊥`. In `rawRecCase_isDirected` (`Case.lean`) and `mem_rawRecCase_ctor` (`Case.lean`), matching tags force `c₂ = c₁` by injectivity of `allCtorHead s` (even if another view `s' ≠ s` specializes the same container), and structural vs nonstructural exclusion uses `AllIsStructure.ctor_unique`.

All remaining laws (`rawRecCase_mono`, `rawRecCaseFamily_isFinitary`, `rawRecCaseFamily_isActionFinitary`, `rawRecCase_le_iSup`, `rawRecCaseFamily_le_iSup`, `rawRecCase_ctor`) use the two finite index sets `Fin (allCtorHead s c).arity` and `Fin (ι.allCtorNIhs s c)` independently and carry over verbatim once `caseArgs` has domain `Fin ((allCtorHead s c).arity + ι.allCtorNIhs s c)`.
- **Unified `recoverMajor` (`Recovery.lean`):** On primary `s₀ < M`, unchanged (checks `Level.rel (E.get η).block.level{ls}`). On auxiliary `M + a`, `recoverMajor` is simply `major` (no `proofConstructor` branch; justified for relevant motives on inhabited views by Lemma 1.5(2), while empty views have bottom `rawRecCase`).
#### Simultaneous least fixed point and $\omega$-Scott continuity (`Fixpoint.lean`)

`RecApprox E ℓ ι := (s : Fin ι.totalSorts) → RawFamily (CtxCat.nil E ℓ)` is a pointwise complete lattice with `RecApprox.iSup_apply`. `recursorHyp` abstracts over `allFieldTele` and `allFieldTelescope` (rank-bounded by Lemma 3.5(4)) and calls `RawFamily.closedApps (V (ι.allCtorIhTarget s c f))` on `ihSubst` (rank-bounded by Lemma 3.5(4)).

`recursorWith := OrderHom.lfp (recursorStep D interp hd)` satisfies `recursorWith_unfold` by `OrderHom.map_lfp`.

**`recursorStep_ωScottContinuous`:** Following `Fixpoint.lean` on `s : Fin ι.totalSorts`, `RecApprox.iSup_apply`, monotonicity of `ctxLam`/`recursorBody`, and `RawFamily.ctxLam_iSup_le` reduce the goal to `recursorHyp ... (⨆ n, C n) s c f ≤ ⨆ n, recursorHyp ... (C n) s c f` (two applications of `RawFamily.ctxLam_iSup_le` and `RawFamily.closedApps_iSup_le` at `ι.allCtorIhTarget s c f`), followed by `RawFamily.decode_apply_iSup_le` (`Fixpoint.lean`) and generalized `rawRecCaseFamily_le_iSup` (`Case.lean`).

Finally, `rawInterpret_isFinitary` (`Interpretation.lean`) uses `RawFamily.IsFinitary.closedApps` on the closed recursor component and its finitely many interpreted arguments, never recursively interpreting a generic source call below its own head rank.

### 3.6 Two-Pass `DefeqR` Soundness Lift (`.noRec` then `.all`)

Fix a **final** well-formed ambient environment `E₂ : Env ζ₂` (`hE : EnvWF E₂`) and level-variable count `ℓ : Nat`. All domains, syntactic labels, worlds, substitutions, and interpretations below live in this fixed ambient `(E₂, ℓ)` (suppressing `piLimit E₂ ℓ`).

Rather than bundling per-head semantic lemmas into proposition-valued interface structures (`EnvSoundAt`/`IndPackage`), `Typing/Defs.lean` and `Semantics/Soundness.lean` index definitional equality directly by `K : HeadRuleSet ζ` (`DefeqR E K`, with `HeadRuleSet.all` = full `Defeq` and `HeadRuleSet.noRec` = `DefeqNoRec` allowing all earlier heads plus `indDF` at `Head.here`) and define `RawSoundR E₂ ℓ K pre : Prop` to mean that every `DefeqR E₁ K` derivation maps along `pre : E₁.as ⟶ E₂.as` to an ambient `RawJudgment` in `E₂` (with `RawSound E₂ ℓ pre := RawSoundR E₂ ℓ .all pre`).

**Lemma 3.7 (`RawSoundR.of_rules` — Restricted derivation induction).** Let `pre : E₁.as ⟶ E₂.as` be a genuine prefix and `K : HeadRuleSet ζ₁`. If every head rule permitted by `K` has its ambient `RawJudgment` sequent in `E₂` (given `RawJudgment` premises in any ambient context `Γ`), then `RawSoundR E₂ ℓ K pre` holds; by snoc induction, any `K`-formed telescope has `RawTeleProperties` (`RawSoundR.properties`).

*Proof.* Structural induction on `DefeqR E₁ K`: core and function rules (`var`, `symm`, `trans`, `sortDF`, `appDF`, `lamDF`, `forallEDF`, `defeqDF`, `beta`, `zeta`, `eta`, `proofIrrel`) dispatch to `RawJudgment.*`; every permitted head rule maps its syntax along `pre`, aligns looked-up block/declaration data via `Env.get_map` and Lemma 1.2, and applies the supplied ambient rule sequent. $\square$

We prove `EnvWF.rawSound` (`∀ {ζ₁} {E₁ : Env ζ₁} (pre : E₁.as ⟶ E₂.as), RawSound E₂ ℓ pre`) by **strong induction on prefix length `ζ₁.length`**.

Every strictly earlier head `η_a` in `E₀` already has `RawSound E₂ ℓ pre_a` from the strong IH, so every semantic property of an earlier container (`motiveTeleProperties`, `allFieldTeleProperties`, `sourceIndexProperties`, `RawTyped.ctor`) is instantiated directly from `hB_a : InductiveWF E₂ η_a` and `RawSound` on `E₀`, with no bundled package structure.

In the step case `pre : (E₀.snoc entry).as ⟶ E₂.as` with `pre_base := (.step .refl) ≫ pre : E₀.as ⟶ E₂.as` (satisfying `RawSound E₂ ℓ pre_base` by IH):

- If `entry` is `.axiom`, `.opaque`, `.def`, or `.quot`: `RawSoundR.of_rules` with `K = .all` extends `pre_base` directly (for `.def`, applying `pre_base` to `EntryWF`'s body typing; for `.quot`, using the five ambient quotient sequents on the earlier `Eq` head).
- If `entry` is `.inductive I₀` (with `InductiveBlockWF E₀ I₀`, `E' := E₀.snoc (.inductive I₀)`, `η₂ := Head.here.map pre.sigs`, `hB := hE.inductiveWF η₂`, `I := (E₂.get η₂).block = I₀.map pre_base.sigs`), soundness lifts in **two passes** via `RawSoundR.of_rules`:
  - **Pass 1 (`K = .noRec`):** Every earlier head `.there η'` has all rules sound by `pre_base`, and `Head.here` needs only ambient `RawJudgment.indDF` (Lemma 3.8). `RawSoundR.of_rules` immediately yields `hnoRec : RawSoundR E₂ ℓ .noRec pre`.
- **Pass 2 (`K = .all`):** Every remaining per-head inductive lemma takes `hnoRec` (plus `RawSound` on `E₀`) directly as its premise—without separate `K_C`/`K_R` restricted judgments or `IndPackage`—progressing through auxiliary/field/motive formation (Lemma 3.9), `ctorDF` (Lemma 3.10), recursor telescope properties (Lemma 3.11), fixed-point directedness, `recrDF`, and `genericIHProperties` (Lemma 3.12), and finally `iota`, `auxIota`, and `etaStruct` (Lemma 3.13). `RawSoundR.of_rules` then yields `RawSound E₂ ℓ pre`.

#### Pass 1: Ordinary Payload, Ambient `indDF`, and `RawSoundR .noRec`

**Lemma 3.8 (Pass 1 — `RawJudgment.indDF` and `DefeqNoRec` soundness).** Ordinary-field base properties (`paramTeleProperties`, `ctorTypeFnProperties`, `ctorFieldProperties`, `ordinaryTeleProperties`, `ordinaryPrefixProperties`, `ordinaryTypeJudgment`, `sourceIndexProperties`), ambient `RawJudgment.indDF` at `η₂`, and `hnoRec : RawSoundR E₂ ℓ .noRec pre` hold.

*Proof.* By `(M1)`, `(M2)`, `(M3)`, and `(M5)`, `I₀.params`, `I₀.indices`, `(I₀.ctors s₀ c).ordinary`, and `(I₀.ctors s₀ c).targetIndices` all live in `E₀` (and `InductiveWF.ctorTypeFn` uses only `(M1)` and `(M3)` with `TeleWF ... (fun _ => True)`).

Applying `RawSound E₂ ℓ pre_base` gives all ordinary-field base properties (`Semantics/Soundness/Constructor/Types.lean`, `Recursor/Fields.lean`). Ambient `RawJudgment.indDF` at `η₂` (`Rules/Inductive.lean`) requires only `hB` and `ctorTypeFnProperties`. Combining with `pre_base` on all `.there η'` via `RawSoundR.of_rules` establishes `hnoRec : RawSoundR E₂ ℓ .noRec pre`. $\square$

#### Pass 2: Parameter/Field Transport, `ctorDF`, Recursor Fixed Point, and `iota`/`auxIota`/`etaStruct`

**Lemma 3.9 (`auxParamsProperties`, `motiveTeleProperties`, `allFieldTeleProperties`, whole-field lift `σ_F`, and `TypeEq_nr` transport).** Given `hnoRec`, `auxParamsProperties`, `motiveTeleProperties` (all `s : ι.SortIdx`), generalized `motiveSpine`/`motiveResult`, and `allFieldTeleProperties` hold (taking only `Γ₁`, `hR`, `pps`), and for every auxiliary view `a`, constructor `c`, and slot `f`, the whole-field lift `σ_F` and its further lift `σ_FT` transport `ac.ihTele f`, `ac.ihIndices f i`, and the `TypeEq_nr` conversion `hconv_f` into `CtxCat.allCtorFields`.

*Proof.*

#### 1. `auxParamsProperties`

Over `P_η := ⟨I.params{ls}, hB.paramClosedWF ls⟩` (with `pP_η` from Lemma 3.8), apply `hnoRec` to `(M7)` (instantiated at `ls` via Lemma 3.1) and rewrite by Lemma 1.2(3) to obtain `p_gen : RawTyped P_η (q_gen q) ...` where `q_gen := auxParams I η₂ a ls Expr.var`.

Given ambient `Γ₁` and `pps : ∀ p, RawTyped Γ₁ (ps p) (I.paramType ls ps p)`, `SemanticHom.ofImages` (`Context/Transport.lean`) gives `hσ_P : SemanticHom σ_P` for `σ_P : Γ₁.as ⟶ P_η.as`, and `hσ_P.typed p_gen` (`Context/Transport.lean`) gives `RawTyped Γ₁ (auxParams I η₂ a ls ps q) ...`.
2. **`motiveTeleProperties` and `motiveResult`:** On primary `.inl s₀`, unchanged from `Function/Motive.lean` using Lemma 3.8 and `pre_base` on `(M2)`. On auxiliary `.inr a`, `motiveTele` is `η_a`'s `motiveTele` at `auxParams` (with major sort witness `viewLevel E₂ η₂ ls (.inr a) = (E₂.get η_a).block.level{auxLevels I a ls}`), closed by applying the strong IH on `η_a` at `auxParamsProperties`. `motiveSpine` and both `motiveResult` lemmas generalize verbatim by dispatching on `s : ι.SortIdx`.
#### 3. `allFieldTeleProperties` and whole-field lift `σ_F`

On primary `.inl s₀`, `fieldTele` has `RawTeleProperties` via `ordinaryTeleProperties` (Lemma 3.8) and `(M4)` (using `pre_base` for `fd.tele`, `hnoRec` for `fd.indices`—including when `N = 0`—and Lemma 3.8 / earlier `η_a` for the body type).

On auxiliary `.inr a` (`c' := c.cast aux.nctors_eq.symm`, `n_o := asig.ctorNfields`, `n_r := asig.ctorNrecFields`, `arity := n_o + n_r`): apply the strong IH's `allFieldTeleProperties` for `η_a` at `q_gen` over `P_η` to obtain `pΔ_gen : RawTeleProperties E₂ P_η.as.ctx Δ_gen` where `Δ_gen := ((E₂.get η_a).block.ctors s_a c').fieldTele E₂ η_a (auxLevels I a ls) q_gen` and `Γ_F := CtxCat.extendTele P_η Δ_gen hΔ_gen`.

Verify `Ctx.substN ps arity Δ_gen = allFieldTele E₂ η₂ ls ps (.inr a) c` (covering nested-of-nested `η_a` via `Expr.subst_subst` in `recursiveSourceTele_subst`). Now `hσ_P.tele hΔ_gen pΔ_gen` and `hσ_P.liftTele hΔ_gen pΔ_gen` (`Telescope/Transport.lean`) give `pfield : RawTeleProperties E₂ Γ₁.as.ctx (allFieldTele E₂ η₂ ls ps (.inr a) c)` and `hσ_F : SemanticHom σ_F` for `σ_F := σ_P.liftTele hΔ_gen : (CtxCat.allCtorFields h (.inr a) c).as ⟶ Γ_F.as`.
#### 4. Transporting `ihTele`, `ihIndices`, and `TypeEq_nr` conversions

Applying `hnoRec` to `(M8)` over `Γ_F` (instantiated at `ls`) and transporting along `hσ_F` and `σ_FT := σ_F.liftTele hΔ_f_gen` gives `fieldTelescopeProperties` (`pΔ_f`) and `fieldIndexProperties` (`pidx i`).

For each link `A_r ≡ A_{r+1} : .sort u_r` in the `TypeEq_nr` chain `hconv_f`, `hnoRec` plus `hσ_F.judgment` gives a `RawJudgment` of equality at `.sort u_r`; composing these along `RawJudgment.convert` converts the reflexive `RawJudgment.var (hR.append pfield) (fieldVar j)` link-by-link (without needing unique typing to equate the link universes) and taking `.toRawTyped` gives `RawTyped (CtxCat.allCtorFields ...) (.var (fieldVar j)) (Ctx.pi body (fieldTelescope f))`.

Applying `RawTyped.applyBound` produces `appliedMajorProperties`: `RawTyped (CtxCat.allCtorFieldTarget ...) ((.var (fieldVar j)).applyBound k) body`. $\square$

**Lemma 3.10 (`RawTyped.ctor` and ambient `RawJudgment.ctorDF`).** Ambient `RawTyped.ctor` and `RawJudgment.ctorDF` hold at `η₂` directly from Lemma 3.8.

*Proof.* Follow `Semantics/Soundness/Rules/Inductive.lean` using Lemma 3.8 for `ctorTypeFnProperties`, `paramTeleProperties`, `ordinaryTeleProperties`, and `ctorFieldProperties`. In `RawTyped.ctor`:
- If the carrier is erased (`I.level{ls}.rel = false`), the constructor interprets to `⊥`, fixed by decoder strictness.
- If `hs : I.IsStructure s₀ c` (which requires `hs.no_nested : ι.nnested = 0` and `hs.no_recursive`), the structural branch projects back to ordinary fields using only Pass 1 ordinary data and syntactic `Tm.proj_ctor_label` (no semantic `iota`).
- If the carrier is relevant and nonstructural, expand `piLimit_rawExtend_indValue_of_nonstructural` and Lemma 3.4(5)'s `RawValue.indProjection_ctor`: on `left f`, `projectFields_castAdd` is `rfl`; on `right f`, `projectFields_natAdd` splits on `h : head.IsDirectPrimary f`. If `¬ h` (positive arity or auxiliary target), `projectFields_natAdd` returns the field unchanged (`rfl`).

  If `h : head.IsDirectPrimary f`, let `s' := ⟨(head.sig.recursiveTarget f).val, h.2⟩`; then `recursiveFieldExpr` equals `.ind η₂ s' ls ps₁ is`, and `(pr f).fixed` rewritten by `piLimit_rawExtend_indValue_of_nonstructural` gives `RawValue.indProjection ⟨η₂, s'⟩ (recFd f) = recFd f`, matching the child target in Lemma 3.4(5) identically.

Assembling field and result congruences gives `RawJudgment.ctorDF`. $\square$

**Lemma 3.11 (Recursor telescope and argument properties).** `fieldTelescopeProperties`, `fieldIndexProperties`, `appliedMajorProperties`, `recursiveMotiveResult`, `fieldTargetArgProperties`, `caseTypeProperties`, `caseTeleProperties`, `recrTeleProperties`, `genericTyped`, and `recrBodyProperties` hold for every `s : ι.SortIdx` and `c : Fin (ι.allNctors s)` directly from Lemmas 3.8–3.10.

*Proof.* Each telescope and term is built directly in semantic form from Lemmas 3.8–3.10 (`motiveTeleProperties`, `allFieldTeleProperties`, `appliedMajorProperties`, `motiveResult`, `RawTyped.ctor` at `η₂` for primary `caseTypeProperties` or at `η_a` with `sourceIndexProperties` for auxiliary `caseTypeProperties`, and `Ctx.pi_properties` / `RawTeleProperties.append`) in `Semantics/Soundness/Recursor/{Fields,Case,Typing}.lean`, without needing intermediate `K_C` derivation soundness. $\square$

**Lemma 3.12 (Fixed-point directedness, `recr_value`, `recr_fixed`, ambient `RawJudgment.recrDF`, and `genericIHProperties`).** For every `s : ι.SortIdx`, `recursor_isDirected`, `recr_ideal`, `HasSubstitution.recr`, `HasEquality.recr`, `recrHom_admissible`, `recr_value`, `recr_fixed`, ambient `RawJudgment.recrDF` (`Semantics/Soundness/Recursor/Typing.lean`), and `genericIHProperties` (for arbitrary ambient `RecData h` with semantically typed `pps`, `pms`, `pmins`) hold for `η₂`.

*Proof.*
#### 1. Simultaneous directedness (`recursor_isDirected`)

Prove simultaneously for all `s : ι.SortIdx` by induction on iterate `n` (`step^n ⊥`), then take the directed countable union via `recursorStep_ωScottContinuous` (§3.5) and `fixedPoints.lfp_eq_sSup_iterate`. At `n = 0`, `⊥` is directed. In the successor step, `RawFamily.ctxLam_isDirected` reduces to admissible valuations of `CtxCat.recr hd s`, where minor and major variables are directed.

For each branch `(c, f)`, two applications of `ctxLam_isDirected` (over `allFieldTele` and `fieldTelescope`, from Lemmas 3.9 and 3.11) and `rawApps_isDirected` on the inductively directed `V_w` and `fieldTargetArgProperties` (Lemma 3.11) give directedness of `recursorHyp`.

For `recoverMajor_isDirected`: on auxiliary `.inr a` (or relevant primary), `recoverMajor` is the directed major variable itself (and empty views have bottom `rawRecCase`); on `N = 0` erased-carrier primary with relevant motive, the unchanged `RecData.recovery_eligible`/`recoverMajor_isDirected` (`Recursor/Recovery.lean`) applies. Generalized `rawRecCase_isDirected` (§3.5) and `recrBodyProperties` (Lemma 3.11) close the successor step.
#### 2. `recr_value`, `recr_fixed`, and ambient `recrDF`

Given semantically typed ambient recursor arguments `θ = (ps, ms, mins, is, maj) : Γ → G_s`, form the pushed valuation `ν := pushFin ⊥ ([θ_i]στ)_i`. By `SemanticSubstitution.ofHom` and `RawTeleProperties.admissible_of_images`, `ν` is admissible over `θσ`.

At a relevant motive (`l.rel = true`), `recursor_unfold` and `RawFamily.ctxLam_openBeta` (using `recrTeleProperties` from Lemma 3.11, rank bound from Lemma 3.5(4), finitarity from §3.5, directedness from step 1, and admissibility of `ν`) yield:
   $$[\mathsf{recr}_s(\theta)]\sigma\tau = \mathsf{rawExtend}([B_s[\theta]]\sigma\tau,\;\mathrm{name}_\sigma(\mathsf{recr}_s(\theta)),\;\mathrm{payload}_s(V^*)(\theta\sigma,\nu)).$$
   Decoder idempotence on the directed type and directed payload gives `recr_fixed`. `HasSubstitution.recr` and `HasEquality.recr` follow from the fixed closed component `V*_s`, componentwise substitution/equality of `θ`, and `Tm.map_label`/`Tm.label_eq`. At an erased motive (`l.rel = false`), the recursor interprets to `⊥`, fixed by payload strictness. Combining with the result-type premise establishes ambient `RawJudgment.recrDF`.
3. **`genericIHProperties`:** Over `CtxCat.allCtorFieldTarget h s c f` (with semantically typed actual `pps`, `pms`, `pmins` pulled back along weakening), apply ambient `RawJudgment.recrDF` directly to the weakened parameters, motives, minors, `fieldIndexProperties` (Lemma 3.9), and `appliedMajorProperties` (Lemma 3.9), then abstract over `fieldTelescope` via `RawJudgment.ctxLam` (without needing an intermediate `K_R` derivation pass or generic-to-actual lift). $\square$

**Lemma 3.13 (Ambient `RawSound.iota`, `RawSound.auxIota`, and `RawJudgment.etaStruct` at `η₂`).** The remaining ambient sequents hold at `η₂`.

*Proof.*

#### `RawJudgment.etaStruct`

Requires `hs : (E₂.get η₂).block.IsStructure s c` (carrying `hs.no_nested : ι.nnested = 0`, block-wide `hs.no_recursive`, and `hs.projectable`, without `sort_unique`).

Specializing `ι.SortIdx` to primary sorts via `hs.no_nested` and discharging sibling sorts `other ≠ s` by constant `T → T` motives and identity minors from `structure_projection_type_properties`, `Semantics/Soundness/Structure/{Fields,Case,Projection,Evaluation,Reconstruction,Eta}.lean` apply at sort `s` using Lemma 3.12 (`recr_ideal`, `recr_fixed`, `recr_value` via `recr_structural`), `hs.recAllowed_field` in `Structure/Projection.lean`, `hs.ordinaryLevel_inst_eq_zero_of_eq_zero` in `Structure/Case.lean`, syntactic `hs.projection_spec.iota`, and `rawInterpret_ctor_typed` (no semantic `RawSound.iota` is needed).
- **Erased motive (`u = .zero`, primary `iota` and auxiliary `auxIota`):** Both endpoints are semantically typed at `C : .prop`, so `HasEquality.proofIrrel` closes the equality immediately.
- **Relevant motive (`u.rel = true`) — Primary `iota` (`s₀ : Fin ι.nsorts`, `c : Fin (ι.nctors s₀)`):**
  - If `ι.nnested = 0`: every `recursiveTarget f` is `.inl s'`. Replacing the predecessor-only `recursiveIndexProperties` by Lemma 3.9's `hnoRec` transport of `(M4)` (covering `N = 0` declarations whose recursive target index mentions the current former, such as `P : Prop → Prop | roll : P (P True) → P True`), `Semantics/Soundness/Recursor/Iota.lean` (including `proofConstructor_instance`, `recursiveField_prop`, and `recoveredField_eq_instance`) applies with Lemmas 3.10–3.12.
  - If `ι.nnested > 0`: by Lemma 1.5(1), `I.level{ls}.rel = true`, so the carrier is relevant (`recoverMajor` is identity, no `proofConstructor` branch) and the unified relevant-carrier argument below applies identically with `allCtorHead (.inl s₀) c = ⟨η₂, s₀, c⟩`.
#### Relevant motive (`u.rel = true`) — Auxiliary `auxIota` (`a : Fin ι.nnested`, `c : Fin (ι.auxNctors a)`)

Write `p, M, N` for the actual parameters, motives, and minors in `Γ₁`, `z = (fds, recFds)` for the full actual public field tuple of length `arity = n_o + n_r`, `κ := .ctor η_a s_a c' (auxLevels ...) (auxParams ...) fds recFds`, `t := allTargetIndex E₂ η₂ ls p fds (.inr a) c`, and `g_f := auxIotaIH E₂ η₂ ls u p M N a c fds recFds f`.

Fix any world map `σ₁ : Y → Γ₁` and admissible valuation `τ` over `σ₁`, and set `X_i := [z_i]σ₁τ`. Since `a : Fin ι.nnested` and `c : Fin (ι.auxNctors a)` witness `ι.nnested > 0` and `0 < ι.auxNctors a`, **Lemma 1.5(2)** (using `(M6)` and `(M9)`) guarantees `hcar : (E₂.get η_a).block.level{auxLevels I a ls}.rel = true`.
1. *Valuations and explicit field section:* Instantiate `η_a`'s `sourceIndexProperties` at `auxParamsProperties` and ordinary fields `fds` to get `RawTyped` for `t`, and instantiate `η_a`'s ambient `RawTyped.ctor` at `auxParamsProperties`, `fds`, `recFds` to get `RawTyped` for `κ`.

This completes `θ = (p, M, N, t, κ) : Γ₁ → G_{.inr a}` with pushed admissible valuation `ν` over `θσ₁` (Lemma 3.12). Form the instance map `d = (θ, z) : Γ₁ → G_{.inr a}.F` (`inst.fieldsHom`) and section `S := (inst.section ...).pullback σ₁` over `θσ₁` with field labels `n_i = name_{σ₁}(z_i)` (by `Tm.map_label`).

By `RawTeleProperties.extend_admissible` (using `pfield` from Lemma 3.9 and specialization naturality from Lemma 3.3b(1)), `d` has a semantic substitution over `σ₁` with the explicit pushed source valuation `ν_F := pushFin ν X` (admissible over `dσ₁`) and the same target valuation `τ`, and gives `SemanticHom d`.
  2. *Unfolding the LHS and observing the public major:* By Lemma 3.12 (`recr_value`), `[auxIotaLhs]σ₁τ = rawExtend([auxIotaType]σ₁τ, name_{σ₁}(auxIotaLhs), payload_{.inr a}(V*)(θσ₁, ν))`. Since `recoverMajor` on `.inr a` is identity and `hcar = true`, `rawInterpret_ctor_typed` evaluates the major lookup in `ν` to `RawValue.ctor (allCtorHead (.inr a) c) n X`.
3. *Structural container `ProjectsFrom` check:* If `hstruct : (E₂.get η_a).block.IsStructure s_a c'` (so `η_a` has `0` indices and `0` old recursive fields, placing no restriction on the view's `nIhs`), form `CtorSection.ofMajor` in `G_{.inr a}` using `η_a`'s `projHom` at `auxParams ... ps_gen` and pull back along `θσ₁`.

By Lemma 3.3b(1), `Tm.map_label`, and `Tm.proj_ctor_label` on `η_a` at `auxParams ... p`, its `i`-th label equals `name_{σ₁}(z_i) = n_i`; by `CtorSection.eq_of_names_eq`, this projected section equals `S`, proving `S.ProjectsFrom hstruct (name_{σ₁}(κ))`.
  4. *Applying `rawRecCase_ctor`:* By generalized `rawRecCase_ctor` (§3.5, using steps 2–3 and directedness of each `X_i`), `payload_{.inr a}(V*)(θσ₁, ν)` equals `rawApps ([N_{.inr a, c}]σ₁τ) (n ++ ihNames) (X ++ ihVals)` where `ihNames f := S.ihName f` and `ihVals f := rawApps ((recursorHyp ... (.inr a) c f).app (θσ₁) ν) n X`.
  5. *Evaluating each IH value and label (`recursorHyp_eq` + `ctxLam_openBeta` + `pe.subst`):* For each `f : Fin asig.nIhs`:
     - Expanding the `Ctx.lam` syntax of `G_f` via `rawInterpret_ctxLam` (rank from Lemma 3.5(4)) and `rawInterpret_recr` (`u.rel = true`) gives `recursorHyp_eq`: `recursorHyp ... (V*) (.inr a) c f = RawFamily.ctxLam ... (rawInterpret G_f)`.
     - Applying `RawFamily.ctxLam_openBeta` over `allFieldTele` (using finitarity of `rawInterpret G_f`, ideality of `G_f` from Lemma 3.12(3), `pfield` from Lemma 3.9, rank bound from Lemma 3.5(4), and admissibility of `ν_F = pushFin ν X` from step 1) evaluates `ihVals f` to `[G_f](dσ₁, ν_F)`.
     - Applying `pe.subst` (using `HasSubstitution` of `G_f` from Lemma 3.12(3) and step 1) rewrites `[G_f](dσ₁, ν_F)` to `[G_f.subst fieldsSubst]σ₁τ = [g_f]σ₁τ` by Lemma 3.3b(3).
     - By Lemma 3.3b(4), `ihNames f = S.ihName f = name_{σ₁}(g_f : H_f[d])`.
6. *Evaluating `auxIotaRhs` via `RawTyped.apps` and auxiliary `forall_caseSubst`:* Transporting Lemma 3.12(3)'s `RawTyped` for `G_f : H_f` along `SemanticHom d` and rewriting by Lemma 3.3b(3) gives `RawTyped Γ₁ g_f (auxIHTypeWith ... f)`.

Constructing the auxiliary `caseSubst` over `Γ₁` and applying `RawTyped.apps` with `caseTeleProperties`, `caseTypeProperties` (Lemma 3.11), and `hmins (.inr a) c` identifies `rawApps ([N_{.inr a, c}]σ₁τ) (n ++ ihNames) (X ++ ihVals)` with `[auxIotaRhs]σ₁τ`.
  7. *Removing the outer decoder:* By `Tm.label_eq` applied to syntactic `Defeq.auxIota`, `name_{σ₁}(auxIotaLhs) = name_{σ₁}(auxIotaRhs)` at `auxIotaType`. By fixedness of `auxIotaRhs` at `auxIotaType`, `rawExtend([auxIotaType]σ₁τ, name_{σ₁}(auxIotaRhs), [auxIotaRhs]σ₁τ) = [auxIotaRhs]σ₁τ`, establishing `HasEquality` and ambient `RawSound.auxIota`. $\square$

With Lemmas 3.8–3.13 complete, `RawSoundR.of_rules` with `K = .all` establishes `RawSound E₂ ℓ pre`, closing the strong induction on prefix length.

**Theorem 3.16 (Extended Soundness: `EnvWF.rawSound`, `Defeq.rawSoundness`, `CtxWF.bottom_admissible`).** For every `hE : EnvWF E₂` and every genuine prefix `pre : E₁.as ⟶ E₂.as`, `RawSound E₂ ℓ pre` holds; specializing `pre := .refl` gives `Defeq.rawSoundness`, and snoc induction on `hΔ : E₂[Δ] ⊢ ok` gives `CtxWF.bottom_admissible` (`Semantics/Soundness.lean`). $\square$

### 3.7 Proofs of the Three Theorem Groups

#### Group 1: Definitional Inversion (Theorems 2.1–2.4)

*Proof.* `Semantics/Inversion.lean` requires: (i) `Defeq.rawSoundness` and `CtxWF.bottom_admissible` (Theorem 3.16); (ii) the public type-code decoding equations `rawInterpret_sort`, `rawInterpret_forallE`, `rawInterpret_ind_typed`, and `rawInterpret_quot` (all unchanged, since `.sort`, `.forallE`, `.ind`, and `.quot` retain identical definitions and `Shape` representations); and (iii) the `RawValue` read-offs `code_eq_of_ind_eq`, `level_eq_of_sort_eq`, `pair_eq_of_forallE_eq`, and `code_eq_of_quot_eq` followed by `Quotient.exact` on syntactic `Tm`/`Ty` labels.

All three prerequisites hold in the extended theory, so `Semantics/Inversion.lean` and the four wrapper theorems in `Metatheory/Injectivity.lean` hold unchanged. $\square$

#### Group 2: Unique Typing (Theorems 2.5–2.6)

*Proof.* In `Metatheory/Unique.lean`, `UniqTyFrom.recr` (`Unique.lean`) uses only `Defeq.recr_inv` (Lemma 3.2) and works for all `s : Fin ι.totalSorts`. `UniqTyFrom.{app,forallE}` use Group 1's `TypeEq.forallE_inj` and `TypeEq.sort_inj`.

In `Defeq.uniqTy` (`Unique.lean`), all existing branches remain valid (with `recrDF` over `Fin ι.totalSorts`), and the single new branch `| auxIota ... ihlhs ihrhs => exact ⟨(ihlhs hΓ).1, (ihrhs hΓ).1⟩` uses the endpoint typing premises of `Defeq.auxIota` identically to `iota`. `TypeEq.sort_uniq` (`Unique.lean`) uses only `TypeEq.sort_inj` and `Defeq.uniqTy`. $\square$

#### Group 3: Weak-Head Subject Reduction (Theorems 2.7–2.9 and Corollary 2.10)

**Lemma 3.17 (`WHRed.auxIota_defeq`).** For `η : Head ζ (.inductive ι)`, `a : Fin ι.nnested`, `aux := (E.get η).block.auxSorts a`, `η_a := aux.head`, `s_a := aux.sort`, `c : Fin (ι.auxNctors a)`, `c' := c.cast aux.nctors_eq.symm`, if `EnvWF E`, `E[Γ] ⊢ ok`, and `hty : E[Γ] ⊢ .recr η (M + a) ls₁ u ps₁ ms mins is (.ctor η_a s_a c' ls₂ ps₂ fds recFds) : t`, then `E[Γ] ⊢ .recr η (M + a) ls₁ u ps₁ ms mins is (.ctor η_a s_a c' ls₂ ps₂ fds recFds) ≡ (E.get η).block.auxIotaRhs E η ls₁ u ps₁ ms mins a c fds recFds : t`.

*Proof.* Write `hB := hE.inductiveWF η`, `hB_a := hE.inductiveWF η_a`, `ℓ_a := auxLevels (E.get η).block a ls₁`, and `q_a(ps) := auxParams (E.get η).block η a ls₁ ps`.

1. `Defeq.recr_inv hty` (Lemma 3.2) gives `ps'`, `ms'`, `mins'`, `is'`, `maj'`, `hallowed`, `hps : ps' ≡ ps₁`, `hms`, `hmins`, `his : is' ≡ is`, `hmaj : E[Γ] ⊢ maj' ≡ .ctor η_a s_a c' ls₂ ps₂ fds recFds : .ind η_a s_a ℓ_a (q_a(ps')) is'`, `hresult`, and `ht : E[Γ] ⊢ t ≡ motiveResult (ms' (M + a)) is' maj' typ`.
2. `Defeq.ctor_inv hmaj.right` on container `η_a` gives `psc`, `fdsc`, `recFdsc`, `hpsc : psc ≡ ps₂`, `hfdsc`, `hrecFdsc`, and `htc : E[Γ] ⊢ .ind η_a s_a ℓ_a (q_a(ps')) is' ≡ .ind η_a s_a ls₂ psc (targetIndex_a ls₂ psc fdsc) typ`.
3. By `TypeEq.sort_uniq hE hΓ htc` (Theorem 2.6), `Defeq.retype` (`SubjectReduction.lean`), and `Defeq.indDF` on `η_a` (with `q_a(ps')` typed via Lemma 3.3(1)), apply `Defeq.ind_inj hE hΓ` (Theorem 2.3) on container `η_a` at its own result level: this yields `ls₂ = ℓ_a`, `hqInj : ∀ q, ∃ T, E[Γ] ⊢ q_a(ps') q ≡ psc q : T`, and `hisInj : ∀ i, ∃ T, E[Γ] ⊢ is' i ≡ targetIndex_a ℓ_a psc fdsc i : T`.
4. By Lemma 3.3(1) (`auxParams_congr`), `hq : ∀ q, E[Γ] ⊢ q_a(ps') q ≡ q_a(ps₁) q : (E.get η_a).block.paramType ℓ_a (q_a(ps')) q`. Retyping `hqInj q` against `hq' q` and chaining with `hpsc q` and `hq q` (`SubjectReduction.lean`) gives `hq_psc_ps₁ q` and `hps₂_q₁ q : E[Γ] ⊢ ps₂ q ≡ q_a(ps₁) q : (E.get η_a).block.paramType ℓ_a ps₂ q`.
5. Applying `hB_a.ctors s_a c'`'s dependent field congruences (`ordinaryFieldExpr_congr`, `recursiveFieldExpr_congr`, `targetIndex_congr` in order, `SubjectReduction.lean`) converts `fds` and `recFds` from parameters `ps₂` to `q_a(ps₁)`, constructs `hctor : .ctor η_a s_a c' ℓ_a ps₂ fds recFds ≡ .ctor η_a s_a c' ℓ_a (q_a(ps₁)) fds recFds`, and aligns `hmaj'` and `his'`.
6. Converting `ps₁`, `ms`, `mins` to reflexive typings via `paramType_conv`, `motiveType_congr`, and `caseFnType_conv` (Lemma 3.3(2)), deriving `htype`, `hlhs`, and `hrhs` from those reflexive typings via Lemma 3.3(3), applying `Defeq.auxIota`, and chaining through `Defeq.recrDF` and `ht.symm.conv` (`SubjectReduction.lean`) concludes the proof. $\square$

*Proof of Theorems 2.7, 2.8, 2.9, and Corollary 2.10.* `Frame.plug_defeq` (`SubjectReduction.lean`) generalizes `Frame.recr` using Lemma 3.2 (`recr_inv`) and Lemma 3.3(2) (`motiveResult_congr`) for all `s : ι.SortIdx`. `WHRed.defeq` (Theorem 2.7) and `WHRedS.defeq` (Theorem 2.8) add `| auxIota => exact WHRed.auxIota_defeq hE hΔ h` (Lemma 3.17).

`WHRed.klike_all_defeq` (Theorem 2.9) dispatches on `s : ι.SortIdx` to `WHRed.klike_defeq` (primary) and `WHRed.klike_aux_defeq` (auxiliary): each sets `hm := Defeq.proofIrrel hprop hmaj hctor`, applies `hr := (Frame.recr η s ls l ps ms mins is).plug_defeq hE hΓ (hm.retype hE hΓ) hrec`, and finishes with `WHRed.iota_defeq` or `WHRed.auxIota_defeq`.

`WHRed.structAuxIota_defeq` (Corollary 2.10) recovers `hmaj` from `Defeq.recr_inv` and converts its empty index tuple via `hs.no_indices` (requiring no separate `hmaj` premise), applies `Defeq.etaStruct` on `η_a` to equate `maj` with `.ctor η_a s_a c' ℓ_a q_a (projTerms maj) hs.recursive`, lifts through `Frame.recr.plug_defeq`, and finishes with `WHRed.auxIota_defeq`. $\square$

---

## 4. Open Questions and Feature Interactions

### 4.1 What Is Not Proved

Result A (Theorems 2.1–2.10), the certified example suite (`Metatheory/NestedExamples.lean`), and the separate set-theoretic consistency theorem (`SetSemantics/Consistency/Main.lean`, covering well-formed, axiom-free extensions of `ClassicalEnv.E` whose inductive blocks satisfy `Entry.SetSupported`: ordinary `Inductive.SetSmall` blocks and genuinely nested `NestedSupported₀` blocks at both positive and level-zero valuations) are formalised in `kernel/verification/metalean/`. The following questions remain open beyond Result A:

#### 1. Instantiating Specification B for a concrete kernel

Proving that a specific kernel's nested-inductive checker and elaborator satisfy Specification B requires: (a) producing the `TypeEq_nr` conversion witnesses `hconv_f` (and `RecField.indices` typings) inside the family-only fragment `DefeqNoRec` (including nested-of-nested inputs), rather than relying on post-declaration checks with recursors in scope;

(b) coherently permuting arbitrarily interleaved dependent constructor fields into `metalean`'s partitioned `(ordinary ++ recursive)` layout while transporting dependent telescopes, minors, and recursive calls; and (c) identifying the kernel's actual operations, generated recursor types, and computation-rule RHSs with §1's canonical `auxIotaRhs` and `G_f` (and their syntactic labels).
2. **Declarations with self-constructors/recursors in container parameters (e.g. `SelfR`):** Container parameters mentioning the block's own recursor (`SelfR.rec`) violate `NoSelfCtorRecr` and break the strict `headRank < η.rank` decrease used by `rawInterpret` (Lemma 3.5). Covering such declarations requires a different semantic well-foundedness strategy.
#### 3. Set-theoretic logical consistency (`SetSemantics/`)

Result A proves definitional inversion, unique typing, and subject reduction, not consistency (absence of a closed proof of `False`, as illustrated by the `Neg`/`B` example in §2.2).

Logical consistency is proved separately in `SetSemantics/Consistency/Main.lean` under `Entry.SetSupported`, which imposes positivity and universe-smallness conditions (`Inductive.SetSmall` for non-nested blocks and `NestedSupported₀` for nested blocks, covering both positive-level and level-zero/universe-polymorphic valuations; see [nested-inductive-consistency.md](nested-inductive-consistency.md)). Extending consistency beyond `NestedSupported₀` (or adding non-standard axioms) requires separate model constructions.
4. **Large elimination out of `Prop` for `nnested > 0`:** `Subsingleton` currently requires `ι.nnested = 0`. Relaxing this to allow large elimination from `Prop`-valued nested inductives with at most one constructor requires designing an auxiliary recovery mechanism (`Ctor.Eligible`, `recoveryIndex`, `proofConstructor`) across container views.
5. **Weakest possible (necessary) certificate:** `(M1)`–`(M10)` is proved sufficient for Result A, not necessary for every block (for instance, even beyond weakening `(M6)` to inhabited views, `NoSelfCtorRecr` excludes current constructors from stored templates to match `K_F` even though raw rank assigns `.ctor Head.here` rank `η.rank - 1`). Characterizing an exact necessary-and-sufficient certificate is open.

### 4.2 Feature-by-Feature Interactions

#### Proof Irrelevance

Eliminating an erased (`Prop`) container from a relevant outer family can be unsound when the auxiliary minor can recover computationally relevant data from a proof: nesting `Bad : Type` inside `PBox Bad : Prop` (with `mk : Bad → PBox Bad`) would let `Bad.rec_1` eliminate `PBox Bad : Prop` into `Type`, collapsing all inhabitants of `Bad` via `Defeq.proofIrrel` and violating `(M6)` / Lemma 1.5(2).

Relevance domination `I.level ≤ I.level.imax (I_a.level{ℓ_a})` on views with `0 < ι.auxNctors a` (`(M6)`) rules this out while admitting both `T : Prop` inside `PropBox T : Type` and empty `Prop` container views (`VoidP B : Prop` with zero constructors inside `B : Type`).
- **The K-like Rule:** In `metalean`, `WHRed.klike_all_defeq` (`klike_defeq` / `klike_aux_defeq`) is derived from `Defeq.proofIrrel` + `Frame.recr.plug_defeq` + `WHRed.{iota,auxIota}_defeq` given an actual constructor witness `C : S` at the same proposition and indices, and Theorem 2.9 proves it for all `Prop`-valued primary and auxiliary sorts.
#### Structure $\eta$

Outer nested inductives never satisfy `IsStructure` (`no_nested : ι.nnested = 0`), while previously declared structural containers (`Box.{u}`, `Prod`, `DepPair`) keep `IsStructure` (with `projectable`) and `Defeq.etaStruct`.

This rests on three coordinated pieces: (a) `IsDirectPrimary`-guarded `CtorHead.projectFields` leaving auxiliary-targeted fields untouched while projecting direct primary mutual fields onto their child target (Lemma 3.4); (b) `rawRecCase` dispatching on `AllIsStructure` and Lemma 3.13 verifying `ProjectsFrom` via specialized-parameter naturality and `Tm.proj_ctor_label` on `η_a`; and (c) `AuxCtorWF` `TypeEq_nr` conversion witnesses `hconv_f` so dependent structural containers like `DepPair DepNested (fun _ => DepNested)` convert `snd : (fun _ => DepNested) fst` to `DepNested` in Lemma 3.9.
- **Quotients:** Quotients cannot serve as nested containers (not an inductive head; no constructor-indexed dependent eliminator into `Type`), can appear freely in ordinary fields, container parameters, or above nested inductives, and `TypeEq.quot_inj` and `WHRed.{quotIota,quotIndIota}_defeq` are unaffected once `Eq.block` carries `nnested := 0`.
#### Universe Levels and Large Elimination

Primary index universes (`(M2)`), ordinary field universes (`(M3)`), and recursive-field inner binder universes (`(M4)`) are all unrestricted in Result A (accommodating `BigIx : Type 1 → Type` and `RGBox`/`RGTree` directly; `SetSemantics/` additionally requires smallness bounds). Each auxiliary view uses its own instantiated container result level `viewLevel` as the sort witness in `motiveTele`/`recrTele` (accommodating `PropBox T : Type` for `T : Prop`).

Keeping `metalean`'s instantiation-time `RecAllowed ls l` (`(M9)`) together with relevance domination `(M6)` on inhabited views gives Lemma 1.5 without forcing a kernel to adopt declaration-time elimination mode (though any kernel that does satisfies `RecAllowed ls l` automatically).
