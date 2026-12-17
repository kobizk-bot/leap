# Inductive declaration arm, theory side

**Signed by the Astra reviewer and the Fable reviewer.**

2026-12-05 — The signatures cover both arms from one block evidence with the certified step, discovery guards on resolved primary and private roles, the nested level copy that rebuilds every level path through a substituted parameter with Lean 4.35's constructors, rule typing at the public redex type in both arms, source-anchored IH trees compared up to pointwise universe levels, and head exposure by β, ζ and δ. Rust references are at `574a24aeff`. The nested level copy is specified here and its two binds are pinned at Rust `0e0f5ccd8b` (`copy_levels`, `inductive.rs:41-75`, called at `:2752` and `:2841`); the bind at `574a24aeff` is not certified.

The argument below concerns the [standalone block evidence](https://github.com/zksecurity/leap/blob/row24-two-process-witness/kernel/verification/refinement/theory/SessionTheory/Inductive/Checked.lean) at a cut. The [stateful theory proof](stateful-layer-m1c.md) constructs the inductive step from the model’s block layout and evidence.

The standalone proof uses the [inductive interface](inductive-interface.md) and the [session interface](session-interface.md) to derive `BlockArm index fullInd h q` (session interface, section 2.2), for both values of `fullInd`, for a safe block record `q` after a cut `h`. Metalean sources are `kernel/verification/metalean/Metalean` and refinement sources `kernel/verification/refinement`, both at `835d327e5a`; MT is `Metalean/Typing`, FR and MO as in the session theory plan. Rust references are to `kernel/src` at `574a24aeff`; a bare `:n` continues the file last named.

## Scope

The theory library imports Metalean only. For a safe block record it takes the evidence of the run, stated in worlds built from the predecessor world alone, and proves the arm: it constructs the positional block and its decoration, proves `InductiveBlockWF`, builds the successor world, and proves `StepBlock`, the catalogue equation, the ledger and the coupling at the new cut. It proves nothing about Rust, cells' provenance or the checker's memory.

The full arm is sections 7 to 11. The positional arm shares the block, its well-formedness and the successor world with it; its rule clause types each installed rule at the public redex type with the installed decoration (inductive interface, "Statement amendments"), which is a conjunct the full arm proves, and its denotation clause is section 13. Nested discovery uses the interface's `CopyContainerLevels`, the rebuild of every level path through a substituted parameter with stock's constructors, and occurrence guards on the block's primary and freshly allocated private roles. The IH trees of a generated rule are compared with the source presentation up to pointwise equality of universe levels.

## 1. What `InductiveBlockWF` asks, and where the run establishes it

`InductiveBlockWF E I` (MT/Defs.lean:837-845) has four fields.

| Field | Judgment | World and context |
| --- | --- | --- |
| `params` | `TeleWF E _ .nil I.params` | predecessor, empty context |
| `indices s` | `TeleWF E _ I.params (I.indices s)` | predecessor, over the parameters |
| `ctors s c`, ordinary field `f` (`FieldWF`, :775-778) | `E[Γ] ⊢ fd.type : .sort fd.level` | predecessor, `Γ := I.params ++` the ordinary fields before `f` |
| `ctors s c`, recursive field (`RecFieldWF`, :781-790) | `TeleWF E _ Γ fd.tele`; each index in `DefeqNoRec E I` at the target's index type | telescope in the predecessor over `I.params ++ ctor.ordinaryTele`; indices family-only |
| `ctors s c`, `targetIndices` (`IdxWF`, :768-771) | each target index at its index type | predecessor, over `I.params ++ ctor.ordinaryTele` |
| `auxSorts a` (`AuxSortWF`, :824-834) | `relevance`; each parameter in `DefeqNoRec E I` at the container's parameter type; per constructor `ihTele`, `ihIndices`, `ihConv` (`AuxCtorWF`, :807-822) | family-only, over `I.params`, respectively over the specialized field telescope |

The run types every field in a world where the families are declared and every earlier field is a local. So the predecessor rows of the table are not what any check concluded. They are derived here, without any strengthening theorem about dropping constants or variables, by the collapse of section 3.

## 2. The three worlds of the evidence

All three are functions of the predecessor world `W₀` (coupled at `h`) and of closed types typed in it, so no evidence item mentions `I`, the extension by `I`, or `InductiveBlockWF`. Write `ζ₀ := W₀.ζ`, `E₀ := W₀.E`, `ℓ₀` for the number of universe parameters of the block.

```lean
/-- `E₀` extended by `k` axioms of universe arity `ℓ₀` with the closed types `A j`, in order. -/
def axEnvAux (E₀ : Env ζ₀) (A : Fin k → Expr ζ₀ ℓ₀ 0) :
    (i : Nat) → i ≤ k → Env (famAxSigs ζ₀ ℓ₀ i)
  | 0, _ => E₀
  | i + 1, hi => (axEnvAux E₀ A i (Nat.le_of_succ_le hi)).snoc
      (.axiom ((A ⟨i, hi⟩).map (famAxPrefix ζ₀ ℓ₀ i)))
abbrev axEnv (E₀ : Env ζ₀) (A : Fin k → Expr ζ₀ ℓ₀ 0) : Env (famAxSigs ζ₀ ℓ₀ k) :=
  axEnvAux E₀ A k (Nat.le_refl k)
```

`famAxSigs`, `famAxPrefix`, `famAxHeadOf`, `classifyFamAxHead` and `unstepFamAxHead` are ported unchanged from `layered/Layered/Check/FamAxBridge.lean:37-90` (LF below). `famAxEnv E₀ params indices level` (LF:126) is `axEnv E₀ (famFormerType params indices level)` by unfolding; `axEnvAux_get_base`, `axEnvAux_get_fam` and `axEnv_envWF` are LF:176-222 and LF:149-175 with `famFormerType params indices level` replaced by `A` and the hypothesis `∀ j, ∃ u, E₀[.nil] ⊢ A j : .sort u` in place of `famFormerType_isType`.

1. **Predecessor.** `W₀` itself, read through `W₀.pub index h q.before` and `W₀.chk index h q.before`.
2. **Public family-axiom world** `axEnv E₀ As`, `k := p` the number of primary families. `As s : Expr ζ₀ ℓ₀ 0` is the reading of the `s`-th former's written type, with `E₀[.nil] ⊢ As s : .sort _` from the former evidence. Its table is the interface's `publicAxTable`: the predecessor's named rows followed by the family rows, each bound to its axiom head `famAxHeadOf ζ₀ ℓ₀ p s`.
3. **Expanded family-axiom world** `axEnv E₀ (Fin.append As Bs)`, `k := p + r`, `r` the registry length. `Bs a` is the reading of the auxiliary former's cells, bound at a private placement that is not a row of the cut. Its table is the interface's `expandedAxTable`.

The engine's soundness needs a well-formed logical environment at every check; `axEnv_envWF` gives it for both before anything is known about the block. The axiom types here are the written ones. The stage transport (instance 3) and the collapse (instance 2) are stated for the worlds whose axiom types are in telescope form, `(params ++ indices j).pi (.sort level)`; the two have the same signature, hence the same expressions, and the first instance of section 3 identifies their judgments.

## 3. One metatheorem and its instances

**Instantiation of the axioms of `axEnv` by typed closed terms.**

```lean
structure AxInst (E₀ : Env ζ₀) (A : Fin k → Expr ζ₀ ℓ₀ 0) {ζ' : Sigs} (E' : Env ζ')
    (pre : E₀.as ⟶ E'.as) (K' : HeadRuleSet ζ') where
  term : (j : Fin k) → {ℓ : Nat} → (Fin ℓ₀ → Level ℓ) → Expr ζ' ℓ 0
  term_instL : ∀ j {ℓ₁ ℓ₂} (ls : Fin ℓ₀ → Level ℓ₁) (ls' : Param ℓ₁ → Level ℓ₂),
    (term j ls){ls'} = term j (fun i => (ls i){ls'})
  term_typed : ∀ j {ℓ} (ls : Fin ℓ₀ → Level ℓ),
    E'[.nil] ⊢[K'] term j ls : ((A j).map pre.sigs){ls}
  base : HeadRuleSet.all.MapsTo pre.sigs K'

/-- `substFamAxM` (LF:276-315) with `.there η₀` replaced by `η₀.map pre.sigs` and `M.term` by `T.term`. -/
def axInst (T : AxInst E₀ A E' pre K') : Expr (famAxSigs ζ₀ ℓ₀ k) ℓ n → Expr ζ' ℓ n
def axInstCtx (T : AxInst E₀ A E' pre K') : Ctx (famAxSigs ζ₀ ℓ₀ k) ℓ a b → Ctx ζ' ℓ a b

theorem axInst_sound (T : AxInst E₀ A E' pre K') {Γ : Ctx (famAxSigs ζ₀ ℓ₀ k) ℓ 0 n} {e₁ e₂ t}
    (h : (axEnv E₀ A)[Γ] ⊢ e₁ ≡ e₂ : t) :
    E'[axInstCtx T Γ] ⊢[K'] axInst T e₁ ≡ axInst T e₂ : axInst T t
```

*Proof.* The proof of `famAxTarget_to_noRec` (LF:1240-2283) is an induction over all 25 constructors of `DefeqR` (MT/Defs.lean:93-339) and is transcribed with four replacements; nothing else in it depends on the target being `E₀.snoc (.inductive I)` at the family-only rules.
1. Every `.there η₀` becomes `η₀.map pre.sigs`, and every use of `(E₀.snoc (.inductive I)).get (.there η₀) = (E₀.get η₀).map (.step .refl)` (the local `hct1`, `hblk1`) becomes `Env.get_map pre η₀` (`Metalean/Syntax/Env.lean:158`).
2. Each of the 13 side conditions `K.allow η r` discharged there by `trivial` is discharged by `T.base _ _ trivial`. All of them are at images of predecessor heads: a head of kind inductive, quotient or definition is never a family axiom (`unstepFamAxHead`), and `constDF` at a family axiom is the next item.
3. `constDF` at `famAxHeadOf ζ₀ ℓ₀ k s`: the goal's type is rewritten by `axEnvAux_get_fam` and the commutation lemmas to `((A s).map pre.sigs){ls}.wkClosed`, and the goal is `DefeqR.wkClosed (T.term_typed s ls)` (MT/Context.lean:29).
4. The commutation lemmas `substFamAxM_rename`, `_apps`, `_subst`, `_inst`, `_instL`, `_of_prefix` (LF:360-660), `substFamAxCtxM_of_prefix`, `_append`, `_get` (LF:660-690) and `_paramType`, `_allMotiveType`, `_allCaseFnType`, `_allIndexType`, `_recField_instantiatedType`, `_quotRelType`, `_quotCompatType` (LF:954-1210) are restated for `axInst`. Their proofs use the defining equations, `term_instL`, closedness of `term` and replacement 1.

The structural rules (`var`, `symm`, `trans`, `sortDF`, `appDF`, `lamDF`, `forallEDF`, `defeqDF`, `beta`, `zeta`, `eta`, `proofIrrel`) commute by item 4. The head rules (`indDF`, `ctorDF`, `recrDF`, `etaStruct`, `iota`, `auxIota`, `delta`, the five quotient rules) are at predecessor heads and go as in `DefeqR.map` (MT/Map.lean:23), their `RecAllowed` and structure side conditions by `Inductive.recAllowed_map` and `h.map`. ∎

**Instance 1, congruence of the axiom types.** If `E₀[.nil] ⊢ A j ≡ A' j : .sort (u j)` for every `j` and each `A' j` is a type in `E₀`, then every judgment of `axEnv E₀ A` is the same judgment of `axEnv E₀ A'`. Take `E' := axEnv E₀ A'`, `pre` its prefix, `K' := .all`, `term j ls := .const (famAxHeadOf ζ₀ ℓ₀ k j) ls`; `term_typed` is `constDF` followed by `defeqDF` along the mapped, level-instantiated conversion (`DefeqR.map`, `Defeq.instLevel`, MT/InstLevel.lean:34). The lemma `axInst_id` (induction on the expression, by `classifyFamAxHead`) says this `axInst` is the identity. Used with `A' j := (params ++ indices j).pi (.sort level)`, the conversion being the former evidence (primary) and section 6.3 (auxiliary).

**Instance 2, collapse into the predecessor.** `E' := E₀`, `pre := .refl`, `K' := .all`, `A j := (params ++ indices j).pi (.sort level)` and `term j ls := ((params ++ indices j).lam (PUnit.{level})){ls}`, where `PUnit.{l}` is `.ind ηPU 0 (fun _ => l) Fin.elim0 Fin.elim0` at the seed's head `ηPU`, of type `.sort l` (`Projection.lean:315`). `term_typed` is `ctx_lam_typed_R` (LF:790-804) from `TeleWF E₀ _ .nil (params ++ indices j)` and `Defeq.instLevel`. Every family application in the image β-reduces to `PUnit.{level{ls}}` by `ctx_lam_wkClosed_apps_beta_R` (LF:2364). This instance is what removes the families from a judgment; section 5.2 removes the earlier recursive locals after it and states the result.

**Instance 3, stage transport.** `E' := E₀.snoc (.inductive I)`, `pre := .step .refl`, `K' := .noRec`, with `term` the family's own former: `famTargetPrimary` (LF:2321) for `k = p` and `famTargetExtended` (LF:3233) for `k = p + r`, where an auxiliary axiom goes to `famAuxTerm` (LF:2903), the η-expanded `sortType .here (.inr a)`, i.e. the container at the registry entry's levels and parameters. This instance is `famAxTarget_to_noRec` itself, with `famAx_to_typeEqNoRec` and `famAx_to_teleWFNoRec` (LF:2284-2360). It gives the family-only rows of section 1 and the stage readings of `SubmittedIndCorresp`.

**Instance 4, restoration into the public world.** Source `X` (`k = p + r`), `E' := X₀`, `pre` its prefix, `K' := .all`. A primary axiom goes to itself, `term j ls := .const (famAxHeadOf ζ₀ ℓ₀ p j) ls`, and the private axiom of registry entry `a` to the container at the entry's levels and parameter readings, η-expanded over the block's parameters and the auxiliary index telescope:

`term (p + a) ls := ((params↑ ++ auxIndices↑ a).lam (.ind (η a)↑ (s' a) (us a) (fun q => d a q) (fun i => .var _))){ls}`.

`term_typed` holds in the well-formed `X₀`: the parameters `d a q` are typed at the container's parameter types (6.2), the index variables at the container's index types by the entrywise conversion of 6.3 (obtained in `X₀` with its own Π-injectivity), `indDF` at the older head gives the sort `J.level{us a}`, which is `level` (6.3), and `ctx_lam_typed_R` closes the telescope. Write `restore` for this `axInst`.

`extMap_eq`: for every expression `e` of `X`, `extMap e = primMap (restore e)`, syntactically. Both sides are structural; at a primary axiom both give `famIndTerm`; at a private axiom `famAuxTerm` (LF:2903) is the λ over the same telescope of `sortType .here (.inr a)`, which unfolds to the container's `.ind` node at `us a`, the auxiliary parameters and the index variables, and the auxiliary parameters are `primMap (d a q)` by 7.1. So the extended stage map factors through the public world, and a comparison proved in `X₀` with its full metatheory moves to the stage world by instance 3 alone.

## 4. Conservativity and the readings of clean trees

**R1 (conservativity).** With `T` the collapse (instance 2): if `X[Γ.map (famAxPrefix ζ₀ ℓ₀ k)] ⊢ e₁.map _ ≡ e₂.map _ : t.map _` then `E₀[Γ] ⊢ e₁ ≡ e₂ : t`. This is `axInst_sound` with `axInst T (e.map (famAxPrefix …)) = e` (`substFamAxM_of_prefix`, LF:655, restated). A family-axiom world proves nothing new about predecessor expressions.

**R2 (a clean tree's reading descends).** Notation of 5.2. Let a tree be clean at `params↑ ++ Φ[0:m]`: it resolves no family slot, in constants, projection owners and literal supports alike, and no local of an earlier recursive field occurs in it. If `x` is a reading of it (`ExprDenotes`, E/Syntax.lean:613-676 under the views) in `X` through the expanded table at that telescope, then `x° := (axInst T x).subst (σ m)` is a reading of the same tree in `E₀` at `.all` through the predecessor table at `Γ° m`, with the free map restricted to parameters and ordinary locals.

*Proof.* Induction on the derivation, generalized to a telescope extended by the binders inside the tree, with `σ m` lifted over them. `bound`, `sort`: unchanged cells. A free local is a parameter or an ordinary field, which `σ m` sends to its variable. `const`: the slot resolves to a predecessor placement, whose coordinate in `X` is the predecessor's mapped, and `denoteCoord` commutes with the prefix (the session theory's `reads_map`), so the image is the predecessor's denotation by R1's equation. `app`, `lam`, `pi`, `letE`: induction hypotheses. `natLit`, `strLit`: the denotations are closed and built at predecessor placements. `proj`: the owner is a predecessor structure with the same decoration; the subject's reading is the induction hypothesis; the hidden subject typing is a judgment of `X` and maps by C2 of 5.2 at the lifted substitution; the projection-motive witness speaks of predecessor heads only and descends by R1. ∎

R2 uses C1 and C2 of 5.2 at the same `m`, and C1 at `m` uses R2 only for fields before `m`, so the two inductions are one. The predecessor reading `x°` is typed whenever `x` is, by C2, and in the well-formed `E₀` at `.all` any other reading of the tree is convertible to it (`exprDenotes_unique_defeq_gen`, `layered/Layered/Nbe/Sound/SpinesAndCheckRules.lean:241`), so it is a `TypedRead`.

A reading with a projection carries hidden parameters chosen with the subject's type, so `x` need not be the image of a predecessor expression even for a clean tree, and `x°` may differ from the stage image of `x` in those parameters. For a clean tree without projections `x = x₀.map (famAxPrefix …)` syntactically, and then the stage image of `x` and the image of `x°` in the stage world are the same expression up to the renaming of field variables. With projections their conversion at the family-only rules is the coherence of readings at a stage (L8 of section 10); the theory uses it in the constructor clause of section 8.

## 5. Per-index judgments and the collapse of a constructor context

### 5.1 Per-index judgments

A terminal family application under the binders the walk peeled is typed in a family-axiom world, which is well formed. Its arguments are obtained at their telescope entries by `app_inv` and `const_inv` (MT/Inversion.lean:497, 82), Π-injectivity under `EnvWF` and a well-formed context (`TypeEq.forallE_inj`, `Metalean/Metatheory/Injectivity.lean:24-32`) and `PiApps.teleFin` (`layered/Layered/Check/RigidTele.lean:604-611`, a pure statement ported with `PiApps`), which gives each argument at its entry substituted at the earlier ones. Injectivity is used only in the two family-axiom worlds, never in the extension by `I`.

### 5.2 Collapse of a constructor context

Fix a constructor of an expanded member, `X := axEnv E₀ A` the expanded world in telescope form (`A j := (params ++ indices j).pi (.sort level)`, reached by instance 1), and `T` the collapse (instance 2). Let `Φ` be the telescope of its written fields as the run opened them, over `params↑ := params.map (famAxPrefix ζ₀ ℓ₀ k)`: `Φ g` is the reading of the type of the `g`-th field's local. For each field the walk and the evidence give one of:
- an ordinary exit with a clean tree, whose reading is `O g`, and `X[params↑ ++ Φ[0:g]] ⊢ Φ g ≡ O g : .sort (u g)`;
- a recursive exit with argument telescope `Δ g`, target `t g` and indices `κ g`, with `X[params↑ ++ Φ[0:g]] ⊢ Φ g ≡ (Δ g).pi (F (t g) P (κ g)) : .sort (u g)` and `TeleWF X _ (params↑ ++ Φ[0:g]) (Δ g)`.

Clean is as in section 4. For an expression `e` at `params↑ ++ Φ[0:m]` write `e° := (axInst T e).subst (σ m)`, with `σ m` defined next. The positional context is `Γ° m := params ++ (O g)°` over the ordinary `g < m`, in written order.

Define by recursion on `m` the substitution `σ m` from `Γ° m` into `axInstCtx T (params↑ ++ Φ[0:m])`: a parameter goes to itself, an ordinary field to its variable in `Γ° m`, and a recursive field `g` to `(Δ' g).lam PUnit.unit.{level}`, where `Δ' g := (axInstCtx T (Δ g)).subst (σ g)`.

**C1.** `E₀[Γ° m] ⊢ σ m ⊣ axInstCtx T (params↑ ++ Φ[0:m])`.

**C2.** If `X[params↑ ++ Φ[0:m]] ⊢ e₁ ≡ e₂ : t` then `E₀[Γ° m] ⊢ (axInst T e₁).subst (σ m) ≡ (axInst T e₂).subst (σ m) : (axInst T t).subst (σ m)`.

**C3.** If `e` is a reading of a clean tree at `params↑ ++ Φ[0:m]` then `e°` is a reading of that tree in `E₀` at `Γ° m` (R2 of section 4).

*Proof.* C2 at `m` is `axInst_sound` followed by `DefeqR.substitution` (MT/Substitution.lean:187) with C1 at `m`. C3 is R2, proved in the same induction. C1 is by induction on `m`; the step adds field `g = m`.
- Ordinary. The new variable has type `(O g)°` weakened. The required type is `(axInst T (Φ g)).subst (σ g)` weakened. C2 at `g` applied to the evidence conversion gives `E₀[Γ° g] ⊢ (axInst T (Φ g)).subst (σ g) ≡ (O g)° : .sort (u g)`, and `defeqDF` concludes.
- Recursive. C2 at `g` applied to the evidence conversion gives `(axInst T (Φ g)).subst (σ g) ≡ (Δ' g).pi (((params ++ indices (t g)).lam PUnit.{level}).wkClosed.apps _) : .sort (u g)`. The body β-reduces to `PUnit.{level}` by `ctx_lam_wkClosed_apps_beta_R` (LF:2364), whose substitution premise is the per-index judgments of 5.1 mapped by C2, and the reduction is carried under `Δ' g` by the Π congruence over a telescope (LF:2888, `typeEqNoRec_pi_congr`, restated for an arbitrary rule set). `TeleWF E₀ _ (Γ° g) (Δ' g)` is the evidence telescope mapped by C2 entry by entry, so `ctx_lam_typed_R` (LF:790) types `(Δ' g).lam PUnit.unit.{level}` at `(Δ' g).pi PUnit.{level}`, and `defeqDF` moves it to the required type. ∎

Consequences, each a positional component of section 7 obtained in the predecessor:
- for an ordinary field `f`: `E₀[Γ° f] ⊢ (O f)° : .sort (u f)`, from the run's `X[params↑ ++ Φ[0:f]] ⊢ Φ f : .sort (u f)`, the evidence conversion and C2, C3;
- for a recursive field: `TeleWF E₀ _ (Γ° g) (Δ g)°`, since each domain of `Δ g` is clean (the walk refuses a family occurrence in a domain and a dependence on an earlier recursive field, `kernel/src/inductive.rs:262-268`), and each index `(κ g i)°` at its entry of the target's index telescope, which is a predecessor telescope, from 5.1 and C2, C3 (the indices are clean by `ind_app`, :224-229, and :275);
- for the result: each target index at its entry of its family's index telescope over `Γ°` of all fields (clean by `kernel/src/inductive.rs:223-229` and :1369-1377).
All of these are then weakened to the full ordinary telescope where the positional component asks it (`Defeq.wkN`, MT/Telescope.lean:246).

In terms of the evidence of section 12, the context entry `Φ g` is the type of the field's local, and the two displayed conversions are the exit conversion of the written domain `Φw g` composed with `ann_conv`.

C1 to C3 are stated for the prefix `Φ[0:m]`. They hold with the same proof for any sub-telescope of the written fields that contains, with each member, the fields its written annotation needs, when the evidence judgments are given in that sub-telescope; section 11 uses this form.

## 6. The evidence

The evidence is syntactic data over the interface's views, and typed items stated for every coupled `W₀` in the three worlds of section 2. Names of the syntactic data (`Member p r`, `BlockRaw H`, `OpenBinder H`, `FieldWalk`, `FieldExit`, `DiscoverAuxEntry`, `AuxSpecKey`, `GeneratedPackage`, `GenerateViews`) are the inductive interface's. `p` is the number of primary families, `r` the registry, `k := p + r.length`, `X₀ := axEnv E₀ As` the public and `X := axEnv E₀ (Fin.append As Bs)` the expanded world, both with written axiom types.

### 6.1 Formers (predecessor)

- The common universe parameters, and typed readings `As s : .sort (uA s)` of each written former type in `E₀[.nil]`.
- The common parameter telescope `params` with `TeleWF E₀ _ .nil params`, per former its index telescope `indices s` with `TeleWF E₀ _ params (indices s)`, the common level `level`, and `E₀[.nil] ⊢ As s ≡ (params ++ indices s).pi (.sort level) : .sort (uA s)`. These are the checks of the former phase with the WHNF steps that found the binders, as conversions.

### 6.2 Public constructors and occurrences (public family-axiom world)

- For each original constructor a typed reading `Cty s c` of its written type in `X₀[.nil]`.
- For each registry entry `a` and each parameter `q` of its container: a typed reading `d a q` of the abstracted parameter tree at `params↑`, with `X₀[params↑] ⊢ d a q : τ a q`, and the conversion in the same context of `τ a q` to the container's parameter type at the entry's levels and the earlier `d a _`. This is the full inference of the saved occurrence (`check_occurrences`, `kernel/src/inductive.rs:2359-2380`), split by 5.1.

### 6.3 Auxiliary formers (predecessor)

The formers of the expanded block, auxiliary ones included, are checked before any member is in scope (`check_formers_and_domains`, `kernel/src/inductive.rs:1003-1015`), so an accepted block has auxiliary former cells that read in the predecessor. For each registry entry `a` with container block `J` at head `η a`, sort `s' a`, levels `us a`:
- a typed reading `Bs a : .sort (uB a)` of the auxiliary former's cells in `E₀[.nil]`, the index telescope `auxIndices a` with `TeleWF E₀ _ params (auxIndices a)` (this is `hauxIdx`), and `E₀[.nil] ⊢ Bs a ≡ (params ++ auxIndices a).pi (.sort level) : .sort (uB a)`, as in 6.1;
- the equality of the container's result level at `us a` with `level` (`check_container_levels`, :2620-2647), which is `hlevelEq` since levels are a quotient.

The comparison of `auxIndices a` with the container's index telescope at the auxiliary parameters is derived, not given, and it is derived in the public family-axiom world, where every parameter tree reads. The auxiliary former's cells are the container former's stored type at `us a` with its parameter binders instantiated at the parameter trees (`add_auxiliary`, `kernel/src/inductive.rs:2591-2593`). (i) By S1 of 7.3 in `X₀`, with the parameter readings `d a q`, those cells read as the Π over the block parameters of the container's stored former reading at `us a` and `d a`. (ii) `Bs a` mapped along the prefix is also a reading of those cells in `X₀` (the session theory's `reads_map`; the cells read in the predecessor because the parameter trees that mention a family do not occur in them), and it is typed, so the two readings are convertible in the well-formed `X₀` (`exprDenotes_unique_defeq_gen`). (iii) The container's former row gives its head term typed at the stored type's reading and at `(J.argTele (s' a)).pi (.sort J.level)`, so the two are convertible by uniqueness of types in `E₀`; instantiating levels and substituting `d a` (typed by `d_typed`, section 12) carries this to `X₀`. (iv) Composing (i) to (iii) with `A_conv` for the member `p + a` and applying Π-injectivity in `X₀` entry by entry gives, for each index position, the conversion in `X₀` between the entry of `auxIndices a` and the container's `indexType` at `us a` and `d a`. Instance 3 at the primary target moves it to the family-only rules, where `d a q` becomes `params q`; this is the `TypeEqNoRec` that `famTargetExtended` (LF:3233, hypothesis `hauxIdxEq`) and the auxiliary-target rows of 7.2 use. Nothing here uses the stage world's metatheory.

### 6.4 Expanded constructors (expanded family-axiom world)

For each expanded member and constructor, with `Φ` its opened field telescope:
- a typed reading of the expanded constructor type in `X[.nil]`, and its conversion to `(params↑ ++ Φ).pi (F j P is)`;
- per field `g`: `X[params↑ ++ Φ[0:g]] ⊢ Φ g : .sort (u g)` and the bound `level = 0 ∨ u g ≤ level` (:1337-1341);
- per field `g` its `FieldWalk` with `FieldExit`, and the typed items of 5.2: the conversion of `Φ g` to the clean presentation or to `(Δ g).pi (F (t g) P (κ g))`, at `.sort (u g)`, and `TeleWF X _ (params↑ ++ Φ[0:g]) (Δ g)` on a recursive exit;
- the return application `F j P is` typed at `.sort level` in `X[params↑ ++ Φ]`;
- for a primary member, the comparison with the public constructor: the raw replacement relation of the signed discovery between the original and the expanded constructor trees, which is syntactic data.

### 6.5 Elimination and generation

The elimination choice with its per-field disjunction (fixed target index or propositional field) on the raw trees of the single constructor in the singleton case; and the equality of each installed recursor type and rule right-hand side with the output of `GenerateViews`, which is syntactic data.

### 6.6 Reserved names

If a row of the block is named `Nat`, `Nat.zero`, `Nat.succ`, `Bool`, `Bool.true`, `Bool.false`, `Eq` or `Eq.refl`: the facts the kernel's reserved-signature check establishes for it (`builtins::validate`, `kernel/src/builtins.rs:68-136`: the package shape, the constructor names in order, and identity of the stored type's tree with the canonical type, `check_signature` :140-146 by `same_structure`). Syntactic data.

## 7. Construction of the block and its well-formedness

The target is the structure `InductiveBlockWF E₀ I` itself (MT/Defs.lean:837-845), field by field. The layered `inductiveBlockWF_of_famAx` (`layered/Layered/Check/InductiveSoundness.lean:748-942`) is not the target: for auxiliary constructors it asks for witnesses in a family-axiom world laid out in the container's positional field order and convertible there to the recursive shape, and in the expanded world a private family is an opaque axiom that is not convertible to the container application it stands for, so the run has no such witnesses. The two meet only in the stage world, where the stage map sends the private family to the container application. Its first step (the auxiliary parameters through `famAx_to_noRec`) and the library around it (`FamMap`, `FamTarget`, `famTargetPrimary`, `famTargetExtended`, `famAuxTerm_apps_defeqNoRec`, `CtxEquivNoRec`, `TeleEquivNoRec` and their transport lemmas, LF) are pure Metalean and move into the theory library. Engine-level strengthening (`stage1_strengthen_infer_sort_sound` and companions, InductiveSoundness.lean:488-700) is not used: a constituent that is clean only after head exposure was never inferred by the engine, the collapse is needed for it, and the collapse then covers the written-clean case as well.

### 7.1 The block

`ι` is read off the syntactic data: universe count, parameter count, `p` sorts with their index counts, per primary constructor the numbers of ordinary and recursive exits with each recursive exit's argument count and target, and `r.length` nested sorts, each with its container's signature, the container constructors' field counts, and per auxiliary constructor its IH slots (the recursive exits of the expanded auxiliary constructor: field position in the container's positional order, argument count, target). For a primary constructor the ordinary and recursive positions are the stable partition of its written fields by exit; `decor.ctorPerm` is that partition and `decor.srcFields` the written telescope read in the stage world. For an auxiliary constructor the decoration is the container's, at its specialized parameters.

`I.params := params`, `I.indices := indices`, `I.level := level` (6.1). For a primary constructor: `ordinary f := ⟨(O f)°, u f⟩`, `recursive g := ⟨(Δ g)°, fun i => ((κ g i)°).map (.step .refl), _⟩`, `targetIndices i := (is i)°`, all from 5.2; the `NoSelfCtorRecr` side conditions hold because these are images of predecessor expressions. For an auxiliary sort: `head := η a`, `sort := s' a`, `levels := us a`, and `params q := primMap (d a q)`, where `primMap` is the primary stage map of instance 3 written without reference to `I`:

```lean
def primTerm (params) (indices) (s : Fin p) (ls : Fin ℓ₀ → Level ℓ) : Expr (ζ₀.snoc (.inductive ι)) ℓ 0 :=
  (((params ++ indices s){ls}).map (.step .refl)).lam
    (.ind .here s ls (fun q => .var ⟨q.val, _⟩) (fun i => .var ⟨ι.nparams + i.val, _⟩))
theorem famIndTerm_eq_primTerm : famIndTerm E₀ I s ls = primTerm I.params I.indices s ls
```

The second is by unfolding `indHeadSpec` (`Metalean/Checker/Value/PartialHead.lean:707-714`), whose telescope is `I.argTele s`. This breaks the apparent circle: `substFamAx E₀ I` depends on `I` only through `I.params` and `I.indices`, which are fixed before the auxiliary parameters are defined. The same holds for the extended map with `auxIndices`. For an auxiliary constructor, `ihTele f` and `ihIndices f` are the images under the extended stage map `extMap` of `Δ g` and `κ g` of the corresponding recursive exit `g`, carried from the written field order to the container's positional order by `toPos` (7.3).

### 7.2 The fields except auxiliary constructors

| Field | From |
| --- | --- |
| `params`, `indices` | 6.1 |
| `CtorWF.ordinary`, `RecFieldWF.tele`, `CtorWF.targetIndices` | the three consequences of 5.2; `FieldWF` at `u f` |
| `RecFieldWF.indices`, primary target | the predecessor judgment of 5.2 moved by `DefeqR.map` along `.step .refl` into the family-only rules (every rule is allowed at an earlier head); the index type of a primary target is the predecessor telescope `I.indices t` instantiated |
| `RecFieldWF.indices`, auxiliary target `a'` | the same, followed by the conversion of each entry of `auxIndices a'` to the container's `indexType` at the auxiliary parameters (6.3) |
| `AuxSortWF.relevance` | `l ≤ imax l l` after rewriting by `hlevelEq` (6.3) |
| `AuxSortWF.params` | 6.2 after instance 1 and `famAx_to_noRec` (LF:2329), as in the first step of `inductiveBlockWF_of_famAx` (:869-884): the image of the reading is `params q` by definition, and the type is moved by the conversion of 6.2 through `famAx_to_typeEqNoRec` (LF:2340) |

Elimination: `I.RecAllowed` is proved by the case split of `recAllowed_of_generate_phase3` (`layered/Layered/Check/InductiveEndToEnd.lean:587-630`) restated over the evidence of 6.5. A block with more than one expanded member, in particular every nested block, has `Level.one ≤ I.level` whenever large elimination was chosen. In the singleton one-constructor case each ordinary field is propositional, giving level `.zero` (levels are a quotient, `Metalean/Level/Quot/Basic.lean:47`), or is literally a target index, giving `(targetIndices i).isVar` because `targetIndices` is the image of the reading of the raw index tree and a raw field local reads as its variable; a recursive field cannot be a target index (`independent` on the returned indices, `kernel/src/inductive.rs:1369-1377`), so it is propositional, and since its type is `(Δ).pi (F P κ)` at level `imax … level`, uniqueness of sorts in the well-formed `X` (`Metalean/Metatheory/Unique.lean`) gives `level = .zero`.

### 7.3 Auxiliary constructors

Fix a registry entry `a` and a constructor `c` of its container member, with `Ξ := params↑ ++ Φ` the opened field telescope of the expanded auxiliary constructor in `X` (written order, private heads), and `Γ_F := I.params.map (.step .refl) ++ allFieldTele .here Level.param .var (.inr a) c` (MT/Defs.lean:810-812), the container constructor's positional field telescope at the entry's levels and parameters in the stage world. Write `e^ := extMap e` for the extended stage map (instance 3 at `k = p + r`).

**S1 (a specialized member reads as an instantiation).** Let `SpecializeMember P psC us ds stored specialized` (inductive interface). Let `y` be a reading of `stored`, closed over the universe parameters `psC`, with `y = cparams.pi rest` along its literal parameter prefix, and let `δ q` be readings of the trees `ds q` at the locals of `P`. Then `specialized` reads, at the same table, as `(P's telescope).pi ((rest{us}).subst δ)`, where `{us}` is the instantiation by the readings of `us`. *Proof.* `CopyContainerLevels` carries its substitution law in `Metalean.Level`, so the level copy reads as `y{us}` whichever level function is chosen (`exprDenotes_rename`, `layered/Layered/Check/SuppliedRecs.lean:127-141`, whose hypothesis is exactly that the level relation transports readings along the instantiation); each step of `openPis` is `exprDenotes_peel` (`layered/Layered/Check/RecursorBridge.lean:358`) followed by the raw substitution bridge from `RawTerm.substOne` to `Expr.subst` (`exprDenotes_substOne_raw_aux`, IB:6291, private there and restated); `bindRaw` is `exprDenotes_bindRaw_closed` (IB:4816). The container's stored tree is read in the block's cells by the session theory's T4 (cells only grow), after which all trees are in one arena and a reading depends on the raw tree only (`exprDenotes_rawTerm_eq`, IB:410). ∎

**S2 (replacement reads as restoration).** Let `ReplaceBody … e … out …` (inductive interface), `x` a typed reading of `e` in the public world `X₀` at a telescope `Θ₀`, and `x'` a typed reading of `out` in the expanded world `X` at a telescope `Θ` with `restore Θ` convertible to `Θ₀` in `X₀`. Then `restore x' ≡ x` in `X₀` at the sort of `x`, and consequently `(x')^ ≡ primMap x` at the family-only rules. *Proof.* First, by induction on `ReplaceBody`, there is a reading `x''` of `e` in `X₀` at `Θ₀` with `restore x' ≡ x''`. Hit: `out` is the private family at the block's levels, the locals of `P` and the unchanged trailing arguments; `restore` of its reading is the λ-term of instance 4 applied to them, which β-reduces (`ctx_lam_wkClosed_apps_beta_R`, LF:2364) to the container's node at `us a`, `d a q` at the parameters and the trailing arguments' images; `e` is the container constant at the trees `ds` and the same trailing trees, `d a q` is the reading of `ds q`, and the image under `restore` of a reading of an unchanged tree without private heads is a reading of it in `X₀` (the descent argument of R2, with `axInst_sound` for the hidden typing of a projection). Miss (`app`, `pi`, `lam`, `letE`, `leaf` of `ReplaceBody`): the node is rebuilt from the readings the induction gives for its children, the binder cases under the extended telescope. `proj`: the subject's reading is the induction hypothesis; the hidden parameters are the images under `restore` of those of `x'`; the hidden subject typing is a judgment of `X` and maps by `axInst_sound`; the owner is an older head and its selector certificates, being judgments about canonical terms at that head, map with it. At a hit (`existing`, `allocate`) the parameter arguments have no bound index below the enclosing binders (the kernel refuses a nested parameter that mentions a local, `kernel/src/inductive.rs:2516-2518`), which is what lets the β-step substitute them for the block parameters. Second, `x''` and `x` are two readings of the same tree through the same table in the well-formed `X₀`, and `x` is typed, so `exprDenotes_unique_defeq_gen` (`layered/Layered/Nbe/Sound/SpinesAndCheckRules.lean:241`) gives `x'' ≡ x`, hidden projection parameters included. Coherence is applied once, at the top, in a world that is well formed before the block is: nothing here uses the stage worlds or `EnvWF` of the extension. Finally instance 3 at the primary target maps `restore x' ≡ x` to the family-only rules, and `(x')^ = primMap (restore x')` by `extMap_eq`. ∎

**S3 (the written auxiliary telescope is the container's public telescope).** `CtxEquivNoRec E₀ I (Ξ^) Γ_pub`, where `Γ_pub` is the container constructor's public field telescope (`decor.srcFields` of the container's row decoration) mapped along the history to `E₀`, then into the stage world, instantiated at `us a` and substituted at `params q`. *Proof.* Entry by entry. The expanded field's tree is the replacement of the specialized container field (written ordinals are preserved, inductive interface). S1 reads the specialized field as the instantiation of the reading of the stored constructor type's field; the container row's `CutSem.rows` conversion relates the stored type's reading to the public telescope, split per field by Π-injectivity in the well-formed `E₀`; the family-only substitution by `params q` (typed by `AuxSortWF.params`, 7.2) carries each conversion into the stage world; S2 identifies the stage image of the expanded field with the primary image of the specialized one. The conversions before S2 are proved in `X₀` or `E₀` and mapped by instance 3, so S3 uses no metatheory of the stage world. ∎

What the container's rows retain is enough. `CutSem.rows` gives `RowReads` for the container's former row and constructor row, in the form of the session interface. The constructor row has a typed reading `ty₀` of its stored type and the constructor head term typed at `ty₀{ls}`; the head term is also typed at `ctorHeadSpec … .type`, the Π over the parameters and `srcFields`, so uniqueness of types in the well-formed `E₀` (`Metalean/Metatheory/Unique.lean`) gives the conversion of the stored type's reading to the public telescope that S3 uses. The former row gives the decoration and the container's field exchange in the completed world, the typed pair of substitutions with its per-entry conversions (the completed form of E/Realizes.lean:444-509 for an older head, `RowFieldExchange` of the session interface). Write `toPos` for the substitution from the container's public context into its positional one, mapped to `E₀` and into the stage world, instantiated at `us a` and composed with the substitution of the auxiliary parameters; it is typed between `Γ_pub` and `Γ_F` at the family-only rules of `I`, every rule involved being at a head older than `I`. A family-only judgment moves from `Γ_pub` to `Γ_F` by `DefeqR.substitution` with `toPos`.

The three fields of `AuxCtorWF` for an IH slot `f` at the recursive exit `g`:
- `ihTele`: the evidence `TeleWF X _ (params↑ ++ Φ[0:g]) (Δ g)` is weakened to `Ξ` (`Defeq.wkN`), moved by instance 3 (`famAx_to_teleWFNoRec`, LF:2350, for the extended target), moved along S3 (`teleWFNoRec_ctxEquiv`, LF:2747) and substituted by `toPos`.
- `ihIndices`: the per-index judgments of 5.1 for `F (t g) P (κ g)` take the same route; for a primary target the index type is the predecessor telescope instantiated, for an auxiliary target the conversion of 6.3 is applied last.
- `ihConv`: the evidence conversion `Φ g ≡ (Δ g).pi (F (t g) P (κ g))` takes the same route. On the left its image is the entry of `Ξ^` at `g`, which S3 and `toPos` turn into the entry of `Γ_F` at the positional position of `g`. On the right `famIndTerm_apps_defeqNoRec` (LF:2449) or `famAuxTerm_apps_defeqNoRec` (LF:3075) β-reduces the family's image to `sortType .here (t g)` at the indices, under the Π congruence over `ihTele` (`typeEqNoRec_pi_congr`, LF:2888).

## 8. The submitted correspondence

`SubmittedIndCorresp` (E/Realizes.lean:1095-1129, under the views) for the block of section 7 and the decoration `decor`: `ctorPerm` as in 7.1, `onlyProp` the elimination choice, and

`decor.srcFields s c :=` for a primary member, the chosen stage readings of the written field domains of the original constructor, in source order, at the shared parameters and the earlier written fields (the support-controlled readings of the inductive interface, mapped by `primMap`); for an auxiliary member, the container's `srcFields` at the entry's levels and parameters, in the container's written order (7.3).

So `srcFields` is the written telescope, not the positional one; no syntactic relation between the two is kept, and everything that relates them is the typed exchange X below.

A primary member is *qualifying* when the block is at level zero and the member has one constructor and no index; these are the members whose constructor fields the kernel projects under its propositional test. For a qualifying member the chosen readings satisfy `RawUses o f ↔ SrcFieldMentioned (decor.srcFields s c) f` (inductive interface): a raw occurrence reads as its variable, and a hidden projection parameter mentions only variables of its subject's raw support closed under annotations. This is what lets the signed projection clause, which certifies the earlier fields mentioned in `srcFields`, supply every field the kernel's raw binder test uses.

**X (the field exchange).** There are substitutions `toPub`, `toPos` between the positional context `params ++ allFieldTele` and the public context `params ++ srcFields`, the variable permutations of `TypedFieldExchange` (E/Realizes.lean:458-469), each typed into the other context at the family-only rules, mutually inverse on variables, with `srcFields g ≡ (positional entry of g)[toPub]` in the public prefix of `g`. For a primary member the proof has two parts.

*The per-field conversion.* Let `W g` be the entry of `srcFields` at `g` and `Φ^ g` the stage image of the expanded field's reading. If the registry is empty they are the same chosen reading; otherwise `Φ^ g ≡ W g` by S2 of 7.3 on the field's domain. For an ordinary field the image under instance 3 of the exposure conversion `Φ g ≡ O g` (6.4) gives `Φ^ g ≡ (O g)^`, and `(O g)^` is compared with `(O g)°` mapped and substituted by `toPub` by the comparison of clean readings (section 4, last paragraph). For a recursive field the image of `Φ g ≡ (Δ g).pi (F (t g) P (κ g))`, β-reduced by `famIndTerm_apps_defeqNoRec` (LF:2449) or `famAuxTerm_apps_defeqNoRec` (LF:3075) under `typeEqNoRec_pi_congr` (LF:2888), followed by the same comparison on the clean trees of `Δ g` and `κ g`, gives the positional entry, which is `tele.pi (sortType .here target …)` by the definition of `allFieldTele`.

*The induction along the written order.* `W g` is typed in the written prefix; the per-field conversion is `W g ≡ (positional entry of g)[toPub]`; so the variable of `g` has the positional type substituted, which extends `toPub`, and applying the prefix of `toPos` (typed by the induction hypothesis) to the same conversion gives `(W g)[toPos] ≡` the positional entry, which extends `toPos`.

For an auxiliary member X is the container's exchange, carried as in 7.3.

- `nsortsEq`, `nparamsEq`, and per family the parameter list, index count and constructor count: the construction of `ι`.
- `FamilyStageTable`: the stage table is the interface's `familyStageTable`, the predecessor's public table with the family rows bound at `.ind .here s` and the decoration at `.here`; each of its five clauses is the definition of that table (the session theory's `TWorld.snoc`, `snoc_extends` and `TWorld.bindRole`, T7 to T9, at an inductive head).
- `AuxDiscoverySpec`: the interface's registry is a run of the pure copy of the signed discovery relation; the clause is that run. Its level copy is `CopyContainerLevels` and its occurrence guards are evaluated on the resolved occurrences of the primary families and of the private families already allocated, as the interface states them.
- Former clause: the `TypedRead` in `E₀` at `.all` is the typed reading of 6.1 with coherence from `exprDenotes_unique_defeq_gen` (`layered/Layered/Nbe/Sound/SpinesAndCheckRules.lean:241`); the conversion to `(I.argTele s).pi (.sort I.level)` is 6.1.
- Constructor clause, for `s`, `c`: `C_ty := primMap (Cty s c)`. It is a reading of the written constructor type through the stage table by the reading square of the inductive interface (a public-world reading maps to a stage reading along the stage map), typed at the family-only rules by instance 3; the universal part of `TypedRead` at the family-only rules is L8 of section 10. By the choice of readings, `C_ty` is the Π over the constructor's own parameter domains and the entries of `srcFields`, ending in the family's head term applied to the parameters and the written index readings. The conversion `TypeEqR … C_ty (ctorHeadSpec … ctorPerm srcFields).type` is therefore: the conversions of the constructor's parameter domains to the shared ones (6.1); reflexivity on the field entries, under that context conversion; at the end, the β-reduction of the head term to `.ind .here s Level.param params …` (`famIndTerm_apps_defeqNoRec`, LF:2449) and the comparison of the written index readings with `targetIndices` substituted by `toPub` (clean readings, section 4); assembled by `typeEqNoRec_pi_congr` (LF:2888).
- `fieldExchanges`, for every member and constructor: X. The positional context is well formed at the family-only rules: its ordinary entries are predecessor types mapped, its recursive entries are `tele.pi (.ind .here …)` typed by `indDF` at the new head, which those rules allow, from `RecFieldWF` (primary) and from the container's block at the entry's levels and parameters (auxiliary, 7.3). The public context is well formed by X. The domain equations in both directions are X's conversions, the result-index equations compare the target indices read in the written context with the positional `targetIndices` substituted, by the comparison of clean readings (section 4, last paragraph), and the IH alignment clauses state that `publicIhCoreIdx` enumerates the recursive positions in increasing public order, which is the stable partition for a primary constructor and the container's own alignment for an auxiliary one.

## 9. The generated correspondence

`GeneratedRecCorresp` (E/Realizes.lean:1231-1337, under the views, without `exactRoles`, which the bridge adds). The counts, the owner clauses, `kFlag` and the positionwise constructor labels are read off `GenerateViews` and the installed rows' equality with its output (6.5); `kFlag` uses that `I.level` is pointwise zero exactly when the run's level test succeeded. The typed clauses are four statements about the trees `GenerateViews` builds, each proved by following the construction of the tree. The statements of G1, G2 and G4 are the corresponding conjuncts of the signed structure verbatim (the signature conjunct at :1283-1290, and for each rule the two `TypedRead` conjuncts and the final equation at :1322-1337), so no statement is left to choose; the inductive interface's section on the two rule judgments gives the order of construction, and the lemmas are the following.

**G1 (recursor signature at the constructor stage).** For each member the generated type `Π P M m X z, M X z` has a reading `R_ty` in the stage world through the completed table at `stageCRules`, typed at a sort, with `TypeEqR … stageCRules .nil R_ty (recrHeadSpecWithPerm … decor).type`, and the same conversion at `.all`. The parameter, index and major binders are the former readings of section 8 instantiated at the recursor's universes. The generator's field binders carry the written domains, so a minor's type as read is the Π over the written field readings and one IH binder per recursive position in public order, ending in the motive at the target indices and the constructor applied to the fields. It is typed at `stageCRules`: the field telescope by the constructor evidence moved by instance 3, the constructor application by `ctorDF` (allowed at the new head) from the field variables at the positional types, which `toPos` of X (section 8) supplies, and each IH binder from the recursive exit's conversion. The conversion to the minor of `recrHeadSpecWithPerm` is, binder by binder, the conversion of the generator's field binder to the entry of `srcFields` (the binder is the local's type `Wu g` and `srcFields g` is the written domain `W g`, so this is `ann_conv` of `PubCtorEv`, with coherence of readings, L8, between the restored tree's reading and the chosen one) and, for an IH binder, the β-reduced recursive shape. For an auxiliary member the constructor is the container's at the entry's levels and parameters.

**G2 (each rule at its redex type without the new computation rule).** The rule tree `λ P M m f, m[globalMinor] f ih…` with `ih(j) = λ x, r P M m i (f[j] x)` has a reading `rhsExpr` through the completed table, typed at `publicRuleRedexPiType` at `stageR0Rules`. Its field binders are the written readings and the Π it is checked against has `srcFields`; `lamDF` and the conversions of G1 reconcile them. The recursor constant inside an IH is read as the closed recursor term, typed by `recrDF` (the only rule at the new head that `stageR0Rules` adds) from G1's premises and `I.RecAllowed` (7.2). Each IH is typed under its argument binders: the field variable applied to them is retyped along the recursive exit's conversion to `tele.pi (sortType …)`, so the major, the target indices and the forwarded prefix type the recursor application at `M i (f x)`. The minor variable applied to the fields in written order and the IHs in public order has the type `publicRuleRedexPiType` asks.

**G3 (the universal parts).** Each `TypedRead` above needs every other reading of the same tree, at its rule set, to be convertible to the chosen one. For the generated spine (binders, applications, bound variables, the recursor and minor heads) this is determinacy of the reading. For the subtrees taken from the source (field domains, IH domains, indices) it is L8 of section 10 at `stageCRules` and `stageR0Rules`, and `exprDenotes_unique_defeq_gen` at `.all`.

**G4 (the computation equation).** In `Γ := publicRuleRedexCtx E₁ .here ls l decor idx c`, `rhsExpr.wkClosed.apps allVars ≡ publicRuleSaturatedRedex … : publicRuleRedexRet …` at `.all`, with `E₁ := E₀.snoc (.inductive I)` well formed by section 7. The left side β-reduces along its outer binders to the minor variable applied to the public field variables and the generated IHs. For the right side apply `publicRule_iota_sound_primary` (`layered/Layered/Check/InductiveBridge.lean:9501-9565`), or `publicRule_iota_sound_aux` (:9631ff) with the container's constructor at the entry's levels and parameters. Its premises, in its order:

| Premise | From |
| --- | --- |
| `E₁[Γ] ⊢ ok` | the parameter, motive and minor binders of G1 and the public field telescope `srcFields{ls}` (section 8), weakened to `.all` |
| `B.RecAllowed ls l` | 7.2 |
| the saturated redex typed at `publicRuleRedexRet` | the recursor head specification applied to the prefix variables, the target indices and the constructor application: `recrDF` from the next five rows |
| `ps'`, `ms'` typed | variables of `Γ` at the parameter and motive types of G1 |
| `adaptMins t c₁` typed at `allCaseFnType` | the adapter is the λ over the positional case telescope of the public minor variable applied to the fields in written order and the IHs in public order; the positional field variables are typed at the entries of `srcFields` by `toPub` of X (section 8), and the public minor's type instantiated at these arguments converts to the core case type by X's conversions |
| `fds`, `recFds` typed at the positional field types | the public field variables, typed at the positional entries by `toPos` of X |
| `ps' ++ fds ⊣ (B.params ++ ordinaryTele){ls}` | the two rows above |
| `B.iotaType … : .sort l` | the motive variable applied to the target indices and the constructor application, typed by `appDF` from the rows above |

The lemma gives `publicRuleSaturatedRedex ≡ B.iotaRhs .here ls l ps' ms' adaptMins s c fds recFds`. `iotaRhs` is the adapter applied to the positional fields and the core IHs; β-reducing the adapter gives the minor variable applied to the public fields and the core IHs in public order, the two field substitutions being inverse on variables. It remains to compare, for each recursive position, the core IH (the λ over the positional `tele` of the target's recursor node at the positional indices and the field applied to the telescope) with the generated one (`λ x, r P M m i (f[j] x)` as read): the recursor constant's reading is the closed head term, which `HeadSpec.term_saturate_defeq` turns into the recursor node at the same prefix, indices and major; the binder domains and index arguments are readings in the completed world of the walk's clean trees for `Δ` and `κ`, and the positional `tele` and `indices` are their collapse images mapped, so they are convertible by the comparison of section 4 at `.all` (`exprDenotes_unique_defeq_gen`). λ and application congruence assemble the IH, and the two sides meet at the same minor application. This is the only place where the new block's computation rule is used.

For an auxiliary member `publicRule_iota_sound_aux` (IB:9631-9700) has the first six premises of the table and two field premises in place of the last four: the ordinary field variables typed at the container constructor's ordinary field types at the auxiliary levels and `B.auxParams .here a ls ps'`, and the recursive ones at its `instantiatedType` there. Both are the public field variables carried by the container's exchange (7.3) at those levels and parameters. Its conclusion has `B.auxIotaRhs` in place of `B.iotaRhs`, and the remaining comparison of IHs is the same, with the IH slots of the auxiliary constructor (7.1).

The oriented-rule clause (`OrientedRuleRhs` with its IH witnesses) is syntactic: it is the equality of the installed tree with `GenerateViews`' output, with the IH domain and index trees bound to the source presentation by `TreesAtLevelsEq` (inductive interface). The typed clauses are insensitive to that comparison:

**G5 (levels compared by evaluation).** Two trees related by `TreesAtLevelsEq` have the same readings: they differ only at universe trees that both decode over the rule's ordered universe parameters and have equal evaluations at every valuation of them, the reading of a universe tree is its class in the `Level` quotient, and classes with equal evaluations are equal (`Level.ext`, `Metalean/Level/Quot/Basic.lean:47`). So G1 to G4, proved for the trees the generator builds from the source presentation, hold for the installed trees.

## 10. Stage metatheory through slots

At the three stage rule sets the new head has formation rules only, and the stage worlds are not known to be well formed while the block is being justified, so uniqueness of types, Π-injectivity and injectivity of older type formers are not available there directly. They are obtained by reading the saturated nodes at the new head as applications of variables of a predecessor context. `K` ranges over `stageFRules`, `stageCRules`, `stageR0Rules` (E/Realizes.lean:420-436); `E₁ := E₀.snoc (.inductive I)`; the universe context `ℓ` is fixed.

```lean
inductive Slot (ι : IndSig) (ℓ : Nat)
  | fam (s : Fin ι.nsorts) (ls : Fin ι.nlevels → Level ℓ)
  | ctor (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (ls : Fin ι.nlevels → Level ℓ)
  | recr (s : ι.SortIdx) (ls : Fin ι.nlevels → Level ℓ) (l : Level ℓ)
```

A finite set `S` of slots is *permitted at `K`* when it has only family slots at `stageFRules`, only family and constructor slots at `stageCRules`, and at `stageR0Rules` each of its recursor slots `(s, ls, l)` has `I.RecAllowed ls l`. A *slot context* for `S` is a telescope `Ω : Ctx ζ₀ ℓ 0 N` with a bijection `at : S ≃ Var N`, so that `Ω` has no other binder, ordered with families before constructors before recursors, such that the entry at a family slot is `((I.params ++ I.indices s).pi (.sort I.level)){ls}`, the entry at a constructor slot is the Π over the parameters and the positional field telescope at `ls`, ending in the family slot applied to the parameters and target indices, with each recursive entry's family occurrence read as its slot, and the entry at a recursor slot is the interpretation (below) of `(recrHeadSpec E₁ .here s ls l).type`. Each constructor and recursor slot comes with a chosen *formation derivation* of its entry at the stage rules (L0), and the *support* of a slot is the finite set of slots of lower rank occurring in any judgment of that derivation, intermediate ones included; a family slot has empty support. `S` is *closed* when it contains the support of each of its slots. The closure of a finite set is finite: it is computed rank by rank, recursor slots adding constructor and family slots, constructor slots adding family slots, and nothing is added at the bottom. The support can be larger than the set of slots the entry mentions, because a derivation can pass through a term that its conclusion does not show.

**L0 (slot contexts are well formed).** For a closed permitted `S`, `E₀ ⊢ Ω ok`, by rank. Family slots: 6.1 at `ls` (`Defeq.instLevel`); the entry is a predecessor type. Constructor slots: the formation derivation is the constructor telescope's, from `CtorWF` (section 7) at `ls` with `indDF` at the new head, a derivation at `stageFRules`; L1 at `stageFRules` with the family slots of `S`, which contain its support by closure, interprets it. Recursor slots: the recursor telescope `allRecrTele` is formed at every assignment `(ls, l)`, not only at the installed signature's generic one. The formation derivation is `InductiveWF.allRecrTele` (`Metalean/Typing/Inductive.lean:2245`) restated at `stageCRules` for the block of section 7: on its proof path `sortType_congr` uses `indDF`, `primaryCaseType_congr` and `auxCaseType_congr` use `indDF` and `ctorDF`, and the two lemmas about IHs of the computation rule, which use `recrDF`, are not on the path; `motiveResult_congr` appeals to regularity of its major's typing (:1098), which at a stage is regularity for a quotient-regular rule set (MT/Defs.lean:422) or the sort typing that `allMotiveTele` already provides. L1 at `stageCRules` with the family and constructor slots of `S`, which contain its support by closure, interprets it. Type formation needs no elimination permission; `RecAllowed` is used only in L2. G1 is not used here: it concerns the installed signature at its own universe parameters. Everything is at one fixed `ℓ`; a closed type of an older head is instantiated at its levels before it is interpreted, and no statement relates slots at different assignments.

The interpretation `⟦e⟧_Ω : Expr ζ₀ ℓ (N + n)` of `e : Expr (ζ₀.snoc (.inductive ι)) ℓ n` whose nodes at `.here` all have their slot in `S`: a node at `.there η₀` becomes the node at `η₀` with interpreted arguments; `.ind .here s ls ps is`, `.ctor .here s c ls ps fds rfds` and `.recr .here s ls l ps ms mins is maj` become the slot variable applied, left to right, to the interpreted arguments in that order; variables are shifted past `Ω`; every other constructor is interpreted structurally. Contexts are interpreted entrywise.

L1 and L2 are stated for a derivation together with a derivation of its context's well-formedness at `K`. Without the second, a context entry that no rule ever types could mention a recursor node at `stageFRules`, or one at a level assignment without elimination permission, and no permitted slot set would cover it.

**L1 (`slots_sound`).** Let `E₁[Γ] ⊢[K] e₁ ≡ e₂ : t` and `CtxWFR E₁ K Γ` be given by derivations, and let `S₀` be the set of slots of the nodes at `.here` occurring in any judgment of the two. Then `S₀` is permitted at `K`, and for every closed permitted finite `S ⊇ S₀` and slot context `Ω` for `S`: `E₀[Ω ++ ⟦Γ⟧_Ω] ⊢ ⟦e₁⟧_Ω ≡ ⟦e₂⟧_Ω : ⟦t⟧_Ω`. *Proof.* Permission: by induction on the derivations, every node at `.here` occurring in a judgment occurs as the subject of a formation rule instance at `.here` in them (the nodes of a conclusion come from the nodes of the premises, of the context, and of older blocks' types, which have none); `K` allows only the formation rules of its stage, and an instance of `recrDF` carries `I.RecAllowed ls l` as its side condition. Soundness: induction on the derivation. Structural rules: the interpretation commutes with renaming, substitution and instantiation (it is structural and slot variables are fixed by the substitutions of a derivation). Rules at an earlier head: as in `DefeqR.map`, with the seven commutation lemmas of section 3 restated for `⟦·⟧`. `indDF`, `ctorDF`, `recrDF` at `.here`: iterated `appDF` at the slot variable's Π type; the rule's premises are exactly the argument judgments at the successive telescope entries, and the result type is the telescope's end instantiated (`PiApps.teleFin`, section 5.1, in the forward direction). ∎

**L2 (`slots_back`).** Let `S` be closed and permitted at `K` with slot context `Ω`, and let `ρ_Ω` be the substitution from `E₁`, in a context `Γ`, into `(Ω ++ ⟦Γ⟧_Ω).map (.step .refl)` that sends a slot variable to the closed head term of its role at its universe assignment (`indHeadSpec`, the positional `ctorHeadSpec`, `recrHeadSpec`: `HeadSpec.term`, `Metalean/Checker/Value/PartialHead.lean:156`) and every other variable to itself; it is defined on every variable because `at` is a bijection. It is a typed substitution at `K`, and this is proved together with the round trip, entry by entry of `Ω ++ ⟦Γ⟧_Ω`. On `Ω`, by role rank: a family slot's type is a predecessor expression, its own round trip, and the family's head term is typed at it by `indDF`; a constructor slot's type mentions family slots only, so the round trip of that type is available from the family part of `ρ_Ω` (the lemma below applied to the formation derivation of the constructor telescope), and the constructor's head term, typed by `ctorDF`, is retyped along it; a recursor slot's type mentions family and constructor slots, and its head term is typed by `recrDF` with the `RecAllowed` of its slot and retyped in the same way. On `⟦Γ⟧_Ω`, along the given derivation of `CtxWFR E₁ K Γ` one entry at a time: a variable `x` of `Γ` goes to itself, it has type `Γ x`, and the round trip of the type `Γ x`, which is the lemma below applied to the derivation of `Γ x : .sort _` over the prefix already treated, retypes it at `(⟦Γ x⟧_Ω.map (.step .refl)).subst ρ_Ω`. Under the hypotheses of L1 with `S ⊇ S₀`, both sides come back: `E₁[Γ] ⊢[K] (⟦eᵢ⟧_Ω.map (.step .refl)).subst ρ_Ω ≡ eᵢ : t` for `i = 1, 2`. *Proof.* Induction on the derivation, not on the expression, so that the typings of the subterms are the rule's premises and no inversion at `K` is needed (L6 depends on this lemma). A rule at the new head: the image is the head term applied to the images of the arguments, which the induction hypotheses convert to the arguments, and the saturation lemma of the head specification β-reduces the head term applied to them to the node (`famIndTerm_apps_defeqNoRec`, LF:2449, is the family case; the constructor and recursor cases are the same lemma for their specifications). A structural or older-head rule: congruence from the induction hypotheses; where the conclusion has a substituted term (`beta`, `zeta`, the instantiated result types), the interpretation commutes with the substitution and `DefeqR.inst_congr` (MT/Substitution.lean:258, available at a quotient-regular rule set) combines the hypotheses. A term built only from older heads is its own round trip syntactically. For a type `t` the lemma is applied to the derivation of `t : .sort _` that `regular` gives. ∎

**L3 (uniqueness of types at `K`).** If `E₁[Γ] ⊢[K] e : A` and `E₁[Γ] ⊢[K] e : B` with `Γ` well formed at `K`, then `A ≡ B` at `K` as types. *Proof.* L1 on both derivations in one `Ω`; uniqueness in the well-formed `E₀` (`Metalean/Metatheory/Unique.lean`) gives `⟦A⟧ ≡ ⟦B⟧`; `DefeqR.map` along `.step .refl` (every rule is allowed at an earlier head) and substitution by `ρ_Ω` give the images back in `E₁` at `K`; L2 on `A` and on `B` closes the triangle. ∎

**L4 (Π-injectivity at `K`)** and **L5 (injectivity of an older type former at `K`)**: the same three steps with `TypeEq.forallE_inj` (`Metalean/Metatheory/Injectivity.lean:24-32`) and the injectivity of `.ind` at an earlier head. The interpretation of a Π is the Π of the interpretations and an older `.ind` node is interpreted as itself, so the components the predecessor theorem returns are interpretations, and L2 applies to them.

**L6 (retyping and inversion at `K`).** In a context well formed at `K`:
- retyping: `e₁ ≡ e₂ : t₁` and `e₁ : t₂` give `e₁ ≡ e₂ : t₂` (L3 and `defeqDF`; the predecessor's `Defeq.retype`, `Metalean/Metatheory/SubjectReduction.lean:29`, is not used);
- the inversions of the structural constructors, `app_inv`, `lam_inv`, `forallE_inv`, `letE_inv` (MT/Inversion.lean:463-600, stated there for the full rule set only), and `canonicalProjTerm_typing_inv` (`layered/Layered/Nbe/Sound/SpinesAndCheckRules.lean:116`), by slots;
- the inversions of nodes at a head, `ind_inv`, `ctor_inv`, `recr_inv` (MT/Inversion.lean:269, 122, 195) at *any* head, the new one included, and the three quotient premise inversions that substitution congruence uses (`Metalean/Checker/Value/SubstCongr.lean:309ff`), ported directly.

*Proof of an inversion by slots.* L1 on the given typing; the predecessor's inversion in `E₀[Ω ++ ⟦Γ⟧]` returns components that are arbitrary terms there; `DefeqR.map` along `.step .refl` and substitution by `ρ_Ω` turn every returned judgment into a judgment at `K`, with the components' images as the witnesses; where a returned judgment has an interpretation as its subject, L2 and retyping replace that image by the original term. No returned component needs to be an interpretation. This does not work for a node at the new head: its interpretation is an application of a slot variable, and the predecessor's inversion of that application says nothing about a constructor or recursor node.

*Proof of an inversion at a head, directly.* The proof of MT/Inversion.lean is a rigid induction on the given judgment over the disjunction of the two endpoint shapes; it is repeated at `K`. The case of the node's own formation rule returns its premises together with the rule's side conditions as they stand, `K.allow` at that head and, for `recrDF`, `RecAllowed`; the `symm`, `trans` and `defeqDF` cases are structural, and no other rule of `K` has such a node as an endpoint at the new head, since `K` has no computation or η rule there. Where the original proof re-forms a node to change the type it is stated at, the two `ctorDF` instances are rebuilt with `ordinaryFieldExpr_congr`, `recursiveFieldExpr_congr` and `targetIndex_congr`, and the two `recrDF` instances with `motiveResult_congr`, in their versions at `K`, the same restricted lemmas as on L0's path. At an older head the corresponding lemmas are instantiated at that head with the ambient arguments at `K`, every rule being allowed there. The quotient premise inversions are at an older head; they are ported by the same direct induction, or obtained by slots, where the quotient head is interpreted as itself. ∎

**L7 (substitution congruence at `K`).** `Defeq.subst_congr_or_eq` (`Metalean/Checker/Value/SubstCongr.lean:254`) at `K` in a context well formed at `K`. Its proof is an induction on the expression (:267-308 for the head nodes, :309ff for the quotient nodes). At a structural constructor it uses retyping and the structural inversions of L6. At a node at a head, of any head, it uses `ind_inv`, `ctor_inv` or `recr_inv` and then re-forms the node at the substituted arguments with the constructor and recursor type congruences; these are the direct inversions of L6 and the same restricted congruence lemmas, so the case goes through at the new head with the formation rule `K` allows, and a node whose formation rule `K` does not allow cannot be typed and so does not arise under the lemma's typing hypothesis.

**L8 (coherence of readings at `K`).** The statement of `exprDenotes_unique_defeq_gen` (`layered/Layered/Nbe/Sound/SpinesAndCheckRules.lean:241-452`) with every judgment, context equivalence and substitution equivalence at `K`, the context well formed at `K`, and for each projection of the chosen reading its predecessor selector certificate. *Proof.* The induction of that theorem. Its appeals to well-formedness of the environment are, by line of that proof: `Defeq.retype` (bound, free, sort, const, app, pi and projection cases) by L6; `Defeq.app_inv`, `lam_inv`, `forallE_inv`, `letE_inv`, `canonicalProjTerm_typing_inv` by L6 through slots, and `ind_inv` (at the older owner) by L6 directly; `Defeq.subst_congr_or_eq` (binder, let and projection cases) by L7; `regular` at `K`, which holds for a quotient-regular rule set (MT/Defs.lean:422) and the stage rule sets allow every rule at earlier heads; in the projection case `Defeq.uniqTy`, `TypeEq.sort_uniq` and `Defeq.ind_inj` at the owner by L3 and L5, the owner block's `paramType_congr` from the predecessor's well-formedness mapped forward, and `GenericProjOK.level_unique` and `.congr` on the certificates, as follows. All permissible owners are older heads. ∎

*The projection case of L8.* Both readings read the same projection node, so the table gives the same owner `η₀↑`, constructor and field index; they may differ in the levels `ls₁, ls₂`, the hidden parameters `ps₁, ps₂`, the certificate levels `v₁, v₂` and the subject readings. The induction hypothesis converts the subjects at `K`; L3 on the subject's two types gives `.ind η₀↑ s ls₁ ps₁ ≡ .ind η₀↑ s ls₂ ps₂` at `K`, and L5 gives `ls₁ = ls₂` and `ps₁ ≡ ps₂` at `K`, entry by entry at the owner's parameter types. The chosen reading has its certificate in the predecessor, `GenericProjOK E₀ η₀ ηU s c hi ls v₁ fi` (interface); the other reading carries `GenericProjOK E₁ η₀↑ … v₂ fi` in its own projection premise (E/Syntax.lean:584-594). `v₁ = v₂`: map the predecessor certificate to `E₁` (`GenericProjOK.map`, `Metalean/Checker/Value/Projection.lean:1917`) and apply `level_unique` (:1902-1909) there, `E₁` being well formed when L8 is used. The congruence of the two canonical projection terms at `K` does not come from `congr` in `E₁`, whose conclusion is at the full rule set: interpret `ps₁ ≡ ps₂` and the subjects' conversion by L1, apply `congr` (:2363-2375) in the well-formed `E₀` at the context `Ω ++ ⟦Γ⟧` with the predecessor certificate, whose premises are exactly those two interpreted judgments, and come back by `DefeqR.map`, substitution by `ρ_Ω` and L2; the interpretation of a canonical projection term at an older owner is the canonical projection term of the interpreted arguments, because it is built from the owner's recursor node, λ and substitution.

For stage `F` alone, L1 and L2 say that the public family-axiom world could play the role of `E₀[Ω]`; slots are used because a constructor's type mentions the families and a recursor has one more universe parameter.

## 11. The successor world

`W₁` extends `W₀` by the entry `.inductive I` with decoration `decor` at the new head, and binds the placements of the record's rows: each former to `.ind .here s`, each constructor to `.ctor .here s c`, each primary recursor to `.recr .here (.inl s)` and each numbered auxiliary recursor to `.recr .here (.inr a)`, in the order of the interface's journal delta. Its public table at the new cut is the interface's `completedTable`. This is `extendBindingSnocInd` (FR:758-790) as a `TWorld`, with `BindingsExtendT W₀ W₁ (.step .refl) added` proved as for T7 and T8 of the session theory; the auxiliary constructors have no placement. `EnvWF W₁.E` is `EnvWF.snoc` with `EntryWF.inductive` from section 7. `StepBlock` is sections 8 and 9.

**The certified step.** `ExprDenotesC E₀ I` is the inductive `ExprDenotes` (E/Syntax.lean:613–676) over `E₀.snoc (.inductive I)` with one more premise in its `proj` constructor: the owner is an older head `.there η₀`, and `GenericProjOK E₀ η₀ ηU₀ sSort c hi ls v fieldIdx` holds at the node's levels, certificate level and field, with `ηU₀` the seed head of `E₀`. Forgetting the premise gives `ExprDenotes`. `TypedReadC` is `TypedRead` with its first conjunct an `ExprDenotesC`; its universal conjunct ranges over all plain readings. `StepBlockC` is `StepBlock` with every `TypedRead` at `stageFRules`, `stageCRules` or `stageR0Rules` inside `SubmittedIndCorresp` and `GeneratedRecCorresp` replaced by `TypedReadC`. The arm proves `StepBlockC`, from which `StepBlock` at either value of `fullInd` follows by forgetting: every such stage reading is a chosen reading of section 12 or a generated tree over them, a projection in it has an older owner (a member of the block being declared has no projection yet), and its predecessor certificate is the one L8 is applied with in section 8 and in G3, obtained from the family-axiom reading and its collapse (inductive interface, stage coherence). The [module interface](module-interface.md#evidence-plans-external-sources-and-replay) requires transport of `StepBlockC` because recovering a certificate afterwards would require reflecting a judgment from the successor to the predecessor. This certified step has no Lean transcription. Neither `kernel_sound` nor `kernel_sound_dag` assumes or proves it.

The catalogue, T13: (a) the added placements are the record's by construction; (b) the one new head is bound in the sense of `RolesBound` by the added pairs, which requires a pair for every role of the head: formers and constructors from the submitted block's rows, recursors from the generated rows, whose count is `p + r.length` (6.5); (c) decorations reflect, by the `there` branch of the builder. The ledger, T14: a block adds no axiom row, so `new = []`.

The coupling, T10, by hypothesis:
0. added placements are rows of the record: construction.
1. new rows read. Former rows: the typed reading of 6.1 mapped along `.step .refl`, the head term typed at it by `indDF` and the conversion of 6.1, the decoration, the constructor placements, `RowFieldExchange` for each constructor (session interface, "Constructor telescopes and projection motives"), which is the field exchange X of section 8 completed to `.all`, the level bounds of 6.4 and the level reading. Constructor rows: the general clause (the completed reading of the stored type, typed, and the head term typed at it, by `ctorDF` and the constructor clause of section 8 weakened to `.all`). For a qualifying member also the three items of the session interface's constructor clause for a level-zero member with one constructor and no index: the literal shape of the reading over its written parameter domains and `srcFields` with the terminal conversion (section 12, `PubCtorEv.ty_shape` and `cparams_conv`, mapped by `primMap` and completed); `RawUses ↔ SrcFieldMentioned` (interface); and, for each field `g` with support `S`, the conversion of its written domain to its positional domain in the written sub-telescope on `S`. The last is the per-field conversion of X (section 8) carried out in the sub-telescope: its inputs are the support-restricted exit of `SupportEv` and, for a nonempty registry, S2 at the restricted telescopes, and every step of it (instance 3, the β-reduction at a recursive exit, the comparison of clean readings) is stated for an arbitrary context. Recursor rows: G1 at `.all` and, for the rules, G2 and G4.
2. decorations reflect: as (c).
3. constructor pairs belong to constructor rows: construction.
4. no quotient pair is added; `quotOne` and `quotEq` at `W₁` are those of `W₀` mapped, the block's name being `Eq` only in the case of 5.
5. reserved. If no row of the block has one of the seven names, T11. Otherwise the evidence of 6.6 makes the stored trees the canonical ones and the block a single member with the canonical constructor list, and the block of 7.1 is computed from them.
   - `Eq`: the trees are `Π (α : Sort u) (x : α) (y : α), Prop` and `Π (α : Sort u) (x : α), Eq α x x` (`kernel/src/builtins.rs:204-215`), with two parameters and one index. Their readings give `params = [.sort (.param 0), var 0]`, `indices = [var 0]`, `level = .zero` (levels are a quotient), no field, and target index `var 1`, which is `Eq.block` (`Metalean/Syntax/Eq.lean:16-28`) field by field; the equality `(W₁.E.get .here).block = Eq.block` is by extensionality over the finite index types.
   - `Nat`: no parameter, no index, `zero` with no field and `succ` with one recursive field of arity zero targeting the member. `litC` at the three names gives the head terms, and `litN k` is typed at the former by induction on `k` with `ctorDF`.
   - `Bool`: two constructors without fields, typed by `ctorDF`.
   The clauses for names the block does not declare are T11's argument restricted to those names.
6. projection motives. At older heads the invariant is carried by the session theory's step lemma for the older heads of an extended environment, which does not use the new entry's kind. At the new head the invariant is `PropProjMotiveOKStable W₁.E W₁.pre W₁.indDecor` of the session interface: for a qualifying member and a field `g` in written order, assuming the generic projection certificate of every earlier ordinary field in `SrcFieldMentioned` of the decoration's `srcFields`, the canonical motive of `g` is typed at the sort of `g` (existentially, for a recursive field). The hypothesis is a statement about the decoration, which is transported along environment maps; by the equivalence of section 8 it is the set of raw-used earlier fields.

**P1 (motive of a field).** *Proof.* Let `S` be the support of the written domain of `g` closed, in prefix order, under the written annotations and let values of its members (inductive refinement). The evidence types the domain of `g` in `X` in the sub-telescope of the parameters and `S`, and C1 to C3 of 5.2 hold verbatim for a sub-telescope closed in this way, the induction running over its members in order; so the clean type `(O g)°` is typed in `E₀` in the context `Γ°_S` of the parameters and the ordinary members of `S`, each at its clean type, the recursive members having been removed by the collapse. Every ordinary member of `S` occurs in a later written domain, directly or through an included annotation, so it is raw-used, hence mentioned in `srcFields` (section 8), and has a certificate by hypothesis. Map to the completed world and define the substitution `τ` from the motive's context (the parameters and the major) into `Γ°_S`: a parameter to itself, a member `j` to its canonical projection of the major. `τ` is typed by induction along `S`: the certificate of `j` types its projection at the canonical motive of `j`, which is the clean type of `j` with canonical projections at the slots it mentions and a dummy elsewhere, and `(O j)°.subst τ` differs from it only at slots `(O j)°` does not mention, so the two are the same expression. Hence `(O g)°.subst τ` is typed at the sort of `g`, and it is the canonical motive of `g` for the same reason. For a recursive field the same argument is applied to its base type `(Δ g)°.pi (sortType …)`, whose family occurrence is the completed head and whose auxiliary parameters, at a nested target, have their supports among the parameters (they are the trees `ds` at the block's parameter locals). No strengthening theorem is used: a member of `S` that the clean type does not mention is instantiated by its projection and then does not appear. ∎

Map-stability. The invariant is asked in every well-formed target of an environment map from `W₁.E`, with the certificates given in the target, and certificates do not reflect along a map. So P1 is used in two steps. The first step is the part of the proof before `τ`: the judgments `(O g)°` typed over `Γ°_S`, and for a recursive field its base type, as judgments of `W₁.E` (the predecessor judgments mapped along `.step .refl`). These are mapped to the target by the environment map (`DefeqR.map` for a renaming of heads; the block of the mapped head is the mapped block). The second step, the construction of `τ` and the two syntactic identifications, is then run in the target with the target's certificates; it uses nothing but those judgments, the certificates, and the fact that the decoration at the mapped head is the mapped decoration, so that its mentioned fields are the same.

## 12. Typed evidence fields

This section states the typed part of the evidence as Lean structures, for merging into the inductive interface. It contains Metalean data and judgments only. The interface ties each expression to cells by saying of which slot, through which table and at which telescope it is the chosen reading, and supplies the syntactic fields (walks, registry, replacement, generator output, raw uses, reserved shapes). Fixed throughout: `E₀ : Env ζ₀` with `EnvWF E₀`, the universe count `ℓ₀`, the number `p` of primary members, the registry length `r`, `k := p + r`, and `F j ls := .const (famAxHeadOf ζ₀ ℓ₀ _ j) ls`. For a telescope `Φ` of `n` fields over the parameters, `Φ↾g` is its prefix of the first `g` fields and `Φ g` its entry at `g`, an expression in the context `params↑ ++ Φ↾g`.

```lean
/-- 6.1 and 6.3: the formers of the expanded block, primary members first. -/
structure FormerEv (E₀ : Env ζ₀) (ℓ₀ k : Nat) where
  np : Nat
  params : Ctx ζ₀ ℓ₀ 0 np
  nidx : Fin k → Nat
  indices : (j : Fin k) → Ctx ζ₀ ℓ₀ np (np + nidx j)
  level : Level ℓ₀
  A : Fin k → Expr ζ₀ ℓ₀ 0
  uA : Fin k → Level ℓ₀
  params_wf : TeleWF E₀ (fun _ => True) .nil params
  indices_wf : ∀ j, TeleWF E₀ (fun _ => True) params (indices j)
  A_typed : ∀ j, E₀[.nil] ⊢ A j : .sort (uA j)
  A_conv : ∀ j, E₀[.nil] ⊢ A j ≡ (params ++ indices j).pi (.sort level) : .sort (uA j)
```

`A (castAdd r s)` is `As s` and `A (natAdd p a)` is `Bs a` of section 2. With `fe : FormerEv E₀ ℓ₀ k`: `X₀ := axEnv E₀ (fun s : Fin p => fe.A (castAdd r s))`, `X := axEnv E₀ fe.A`, `P` the parameter variables, and `↑` the map of a predecessor expression or telescope into a family-axiom world along its prefix; the block of a mapped head is the predecessor's block mapped (`axEnvAux_get_base`).

```lean
/-- 6.2 and 6.3: one registry entry. `J` is the container's signature, `η` its head in `E₀`. -/
structure EntryEv (fe : FormerEv E₀ ℓ₀ k) (a : Fin r) where
  J : IndSig
  η : Head ζ₀ (.inductive J)
  sort : Fin J.nsorts
  us : Fin J.nlevels → Level ℓ₀
  d : Fin J.nparams → Expr (famAxSigs ζ₀ ℓ₀ p) ℓ₀ fe.np
  T : Expr (famAxSigs ζ₀ ℓ₀ p) ℓ₀ fe.np
  occ_typed : X₀[fe.params↑] ⊢
    ((indHeadSpec X₀ (η.map (famAxPrefix ζ₀ ℓ₀ p)) sort us).term.wkClosed.apps d) : T
  nidx_eq : J.nindices sort = fe.nidx (natAdd p a)
  level_eq : (E₀.get η).block.level{us} = fe.level
```

`occ_typed` is the one full inference of the entry's own saved application (`check_occurrences`, `kernel/src/inductive.rs:2359-2380`, one `infer` per element of the mapping, and every sibling of an allocated group has its own element: the sibling loop at :2529-2541, the insertion at :2587-2590): the container constant's reading is its head term, applied to the parameter readings. Derived, not given: `d_typed : ∀ q, X₀[fe.params↑] ⊢ d q : (X₀.get (η.map _)).block.paramType us d q`. From `occ_typed` by `app_inv` along the spine (5.1), the head term's type being `(indHeadSpec …).type`, the Π over the container's argument telescope at `us` (typed by `indDF` at the older head and the container block's well-formedness, mapped along the prefix); Π-injectivity in the well-formed `X₀` matches each argument's type with the telescope entry at the earlier arguments, which is `paramType us d q` (`PiApps.teleFin`).

```lean
/-- The exit of one written field in the prefix context `Γ`. -/
inductive ExitEv (fe : FormerEv E₀ ℓ₀ k) {n : Nat} (Γ : Ctx (famAxSigs ζ₀ ℓ₀ k) ℓ₀ 0 n)
    (dom : Expr (famAxSigs ζ₀ ℓ₀ k) ℓ₀ n) (u : Level ℓ₀) : Type
  | ordinary (O : Expr (famAxSigs ζ₀ ℓ₀ k) ℓ₀ n)
      (conv : X[Γ] ⊢ dom ≡ O : .sort u)
  | recursive (arity : Nat) (Δ : Ctx (famAxSigs ζ₀ ℓ₀ k) ℓ₀ n (n + arity))
      (t : Fin k) (κ : Fin (fe.nidx t) → Expr (famAxSigs ζ₀ ℓ₀ k) ℓ₀ (n + arity))
      (tele_wf : TeleWF X (fun _ => True) Γ Δ)
      (conv : X[Γ] ⊢ dom ≡ Δ.pi ((F t Level.param).apps (P ++ κ)) : .sort u)

/-- 6.4: one constructor of an expanded member `j`. -/
structure CtorEv (fe : FormerEv E₀ ℓ₀ k) (j : Fin k) where
  nf : Nat
  Φ : Ctx (famAxSigs ζ₀ ℓ₀ k) ℓ₀ fe.np (fe.np + nf)
  u : Fin nf → Level ℓ₀
  is : Fin (fe.nidx j) → Expr (famAxSigs ζ₀ ℓ₀ k) ℓ₀ (fe.np + nf)
  ty : Expr (famAxSigs ζ₀ ℓ₀ k) ℓ₀ 0
  uTy : Level ℓ₀
  ty_typed : X[.nil] ⊢ ty : .sort uTy
  ty_conv : X[.nil] ⊢ ty ≡ (fe.params↑ ++ Φ).pi ((F j Level.param).apps (P ++ is)) : .sort uTy
  Φw : (g : Fin nf) → Expr (famAxSigs ζ₀ ℓ₀ k) ℓ₀ (fe.np + g)
  dom_typed : ∀ g, X[fe.params↑ ++ Φ↾g] ⊢ Φw g : .sort (u g)
  ann_conv : ∀ g, X[fe.params↑ ++ Φ↾g] ⊢ Φw g ≡ Φ g : .sort (u g)
  bound : ∀ g, fe.level = .zero ∨ u g ≤ fe.level
  exit : ∀ g, ExitEv fe (fe.params↑ ++ Φ↾g) (Φw g) (u g)

/-- 6.2: one original constructor of a primary member `s`, with the chosen written field readings. -/
structure PubCtorEv (fe : FormerEv E₀ ℓ₀ k) (s : Fin p) where
  nf : Nat
  cparams : Ctx (famAxSigs ζ₀ ℓ₀ p) ℓ₀ 0 fe.np
  W : Ctx (famAxSigs ζ₀ ℓ₀ p) ℓ₀ fe.np (fe.np + nf)
  isW : Fin (fe.nidx (castAdd r s)) → Expr (famAxSigs ζ₀ ℓ₀ p) ℓ₀ (fe.np + nf)
  ty : Expr (famAxSigs ζ₀ ℓ₀ p) ℓ₀ 0
  uTy : Level ℓ₀
  ty_typed : X₀[.nil] ⊢ ty : .sort uTy
  ty_shape : ty = (cparams ++ W).pi ((F s Level.param).apps (P ++ isW))
  uP : Fin fe.np → Level ℓ₀
  cparams_conv : ∀ q, X₀[fe.params↑↾q] ⊢ cparams q ≡ fe.params↑ q : .sort (uP q)
  Wu : Ctx (famAxSigs ζ₀ ℓ₀ p) ℓ₀ fe.np (fe.np + nf)
  uW : Fin nf → Level ℓ₀
  W_typed : ∀ g, X₀[fe.params↑ ++ Wu↾g] ⊢ W g : .sort (uW g)
  ann_conv : ∀ g, X₀[fe.params↑ ++ Wu↾g] ⊢ W g ≡ Wu g : .sort (uW g)
```

Each written field has two domains, because `check_ctor` infers the sort of the written domain and runs the walk on it, and then gives the field's local the domain with its outer binder gadgets removed (`kernel/src/inductive.rs:1337-1354`): `Φw g` and `W g` are the readings of the written domain, `Φ g` and `Wu g` those of the local's type, which is what later fields see in their context and what the generator's field binders carry. `ann_conv` is the conversion of `Unannotates` (each strip is δ and β at a gadget's canonical definition). `TeleWF X₀ _ fe.params↑ W` and `TeleWF X₀ _ fe.params↑ Wu` follow by induction along the telescope with `ann_conv` as the context conversion, and likewise for `Φ` in `X`. In `ty_conv` the telescope is `Φ`; the literal binders of `ty` are the `Φw g`, and the conversion includes `ann_conv` at each binder.

`ty_shape` is an equality because `ty`, `cparams`, `W` and `isW` are the chosen readings of one tree and of its literal subtrees. `cparams_conv` is the per-binder check of a constructor's parameter domain against the shared one at the shared prefix (`check_ctor`, `kernel/src/inductive.rs:1313-1335`); `CtxEquiv X₀ cparams fe.params↑` follows by induction on `q`. Derived for `CtorEv`, not given: the return application `(F j Level.param).apps (P ++ is)` is typed in `X[fe.params↑ ++ Φ]`, from `ty_typed` and `ty_conv` by regularity and `forallE_inv` along the telescope, and its sort is `fe.level` by `const_inv`, `app_inv` and uniqueness of types; this is where 5.1 starts. The interface adds, as properties of the chosen readings and of the trees: each `O`, each entry of `Δ`, each `κ i` and each `is i` is the reading of a clean tree (section 4); a field's exit kind, `arity` and `t` are those of its `FieldWalk`; for a nonempty registry the trees of `PubCtorEv.ty` and of the primary `CtorEv.ty` are related by `ReplaceBody`; an auxiliary member's former and constructor trees are `SpecializeMember` outputs followed by `ReplaceBody`.

For a qualifying member the support-restricted items use the interface's indices: `S g` (the strict transitive support of the public written domain of `g` in field-introduction order), `L g` its increasing list in `Fin g.val`, and `thin g a : Fin (np + a) → Fin (np + g.val)` for `a ≤ (L g).length`, which fixes the parameters and sends `np + i` to `np + (L g)[i]`. Since `S h ⊆ S g` for `h ∈ S g`, there is for each `i` an inclusion `inc g i : Fin (np + (L (L g)[i]).length) → Fin (np + i)` of the support of the `i`-th member into the members before it, with `thin g i ∘ inc g i = thin (L g)[i] _`.

```lean
/-- Per written field `g` of the constructor: its two domains in their own support. -/
structure SupportEv (fe : FormerEv E₀ ℓ₀ k) (c : CtorEv fe (castAdd r s)) (pc : PubCtorEv fe s)
    (g : Fin c.nf) where
  dom  : Expr (famAxSigs ζ₀ ℓ₀ k) ℓ₀ (fe.np + (L g).length)   -- expanded world
  domW : Expr (famAxSigs ζ₀ ℓ₀ p) ℓ₀ (fe.np + (L g).length)   -- public world
  uW : Level ℓ₀
  dom_ren  : dom.rename (thin g (L g).length) = c.Φw g
  domW_ren : domW.rename (thin g (L g).length) = pc.W g
```

Given `sv : ∀ g, SupportEv fe c pc g`, the two support telescopes of `g` are defined from the members' own items: `ΦS g` has at position `i` the expression `(sv (L g)[i]).dom.rename (inc g i)`, and `WS g` likewise from `domW`. These are telescopes of written domains; the judgments below are stated over them, the refinement having converted each member's local type back to its written domain by `ann_conv` in the member's own support. By `dom_ren` and the equation for `inc`, renaming the entry at `i` by `thin g i` gives the full entry `c.Φw (L g)[i]`, and the same for `W`; these are the interface's statement that the full-context entries are weakenings of the chosen representatives. The judgments, stated after the telescopes:

```lean
structure SupportTyped (sv : ∀ g, SupportEv fe c pc g) (g : Fin c.nf) where
  dom_typed  : X[fe.params↑ ++ ΦS g] ⊢ (sv g).dom : .sort (c.u g)
  domW_typed : X₀[fe.params↑ ++ WS g] ⊢ (sv g).domW : .sort (sv g).uW
  exit : ExitEv fe (fe.params↑ ++ ΦS g) (sv g).dom (c.u g)
  exit_ren : (exit renamed along `thin g (L g).length`, extended by the identity on the argument
    binders of a recursive exit) = c.exit g
```

`exit_ren` identifies, constructor by constructor of `ExitEv`, the clean presentation, the argument telescope, the target and the indices with those of the full context, and transports the two judgments by renaming. `c.dom_typed g` is `dom_typed` renamed and moved along the context conversion from the written domains to the locals' types. P1 (section 11) runs C1 to C3 on `ΦS g`; the retained conversion of the session interface's constructor clause is the per-field conversion of X (section 8) between `WS g` and the positional domain, from `exit` and, for a nonempty registry, S2 between `(sv g).dom` and `(sv g).domW` at the two telescopes.

Elimination is the interface's `EliminationEv`, stated on the flattened constructor vector `C` of the expanded group with `Fixed c g := BlockRaw.free (fieldId c g) ∈ retIndices c` and `fieldLevel c g`, which is `c.u g` of the `CtorEv` of that constructor:

```lean
def EliminationEv := onlyProp = false →
  (1 < k → Level.one ≤ fe.level) ∧
  (k = 1 → Level.one ≤ fe.level ∨ C = [] ∨
    ∃ c, C = [c] ∧ ∀ g, Fixed c g ∨ fieldLevel c g = .zero)
```

It is the negation of `eliminates_only_into_prop` (`kernel/src/inductive.rs`, the function before `recursor_declarations`: not positive, and then more than one member, more than one constructor, or one constructor with an unfixed data field). In 7.2, `Fixed c g` gives `(targetIndices i).isVar` at the positional variable of `g`: the index tree is the field's local, its reading is the field's variable, `g` is ordinary because a returned index is independent of the recursive fields, and `σ` sends an ordinary field's variable to its positional variable.

## 13. The positional denotation

`PositionalIndCorresp` (E/Realizes.lean:1340-1402) shares `wf` with section 7 and its counts with the construction of `ι`; `exactRoles` is the bridge's. Its conjunct `kIndDenotes` asks a value-checker block denoting the positional block:

```lean
∃ (kI : KInductive) (hctSz : kI.ctors.size = block.types.val.length)
    (hidxSz : kI.indices.size = block.types.val.length),
  KInductive.Denotes (E₀.snoc (.inductive I)) .here kI ((E₀.snoc (.inductive I)).get .here).block ∧
  kI.nlevels = ι.nlevels ∧ kI.params.size = block.params.val ∧ kI.auxSorts.size = ι.nnested ∧
  ∀ s : Fin ι.nsorts, (kI.indices[s]).size = ind.indices.val ∧ (kI.ctors[s]).size = ind.constructors.val.length
```

It holds for every block, by structural reification; nothing about the run is used. `E₁ := E₀.snoc (.inductive I)`, `B := (E₁.get .here).block`, which is `I` mapped along `.step .refl`.

**K1 (levels).** For every `l : Level ℓ` there are `fl : FLevel` and `rl : RawLevel ℓ` with `FLevel.Denotes fl rl` and `⟦rl⟧ = l`: `rl` is a representative of the quotient (`Metalean/Level/Quot/Basic.lean:16`), and `fl` is built by recursion on `rl`, one `FLevel` constructor (`zero`, `succ`, `max`, `imax`, `param`, `Metalean/Checker/Fast/Level.lean:16-21`) per `RawLevel` constructor.

**K2 (expressions).** For every `e : Expr ζ ℓ k` there is `ke : KExpr` with `KExpr.Denotes E ℓ k ke e` (`Metalean/Checker/Value/Syntax.lean:748-900`). Recursion on `e`. A variable `v` is `.bvar (k - 1 - v)`. A sort uses K1. A node at a head `η` uses the position `η.position`, with the constructor's premise `ζ.lookup η.position = some ⟨sig, η⟩` (`lookup_position`, `Metalean/Frontend/Lookup.lean:36`), K1 on its level arguments, and arrays built with `Array.ofFn` from the recursive calls on its arguments: parameters, indices and fields in their `Fin` order, and for a recursor node the motive array of size `ι.nsorts + ι.nnested` with entry `ι.motiveIdx t` the motive of `t`, and the minor array with entry `ι.minorIdx t c` the minor of `(t, c)`; `motiveIdx` and `minorIdx` are bijections onto the index ranges, so the arrays are well defined, and the constructor's premises read them back at those indices (:811-825). Application, λ, Π and let are structural. The `.head` constructor of `KExpr` is not used.

**K3 (telescopes).** For `Δ : Ctx ζ ℓ a b` the array `Array.ofFn (fun j : Fin (b - a) => ke_j)`, with `ke_j` from K2 on `Δ.entry` at `a + j`, satisfies `KTele.Denotes E ℓ a b _ Δ` (:1029-1034): its size is `b - a` and its entries are those.

**K4 (the block).** `kI` is assembled field by field of `KInductive.Denotes E₁ .here kI B` (:1111-1130):
- `nlevels := ι.nlevels`; `params` and each `indices[s]` by K3; `level` by K1;
- each constructor (`KCtor.Denotes`, :1053-1065): ordinary fields with K2 on the type and K1 on the level; recursive fields (`KRecField.Denotes`, :1042-1051) with `target := IndSig.sortIdxToSum target`, `tele` by K3, and each index by K2 applied to `(rf.indices i).instSelf .here`; target indices by K2;
- each auxiliary sort (`KAuxSort.Denotes`, :1093-1109): `containerPos` the position of the container's head in `E₁`, with the lookup premise as in K2, `sort`, `nindices`, levels by K1, parameters by K2 on `(aux.params q).instSelf .here`, and each constructor (`KAuxCtor.Denotes`, :1067-1091) with the four numeric arrays copied from the signature, `ihTele` by K3 and `ihIndices` by K2 on the `instSelf .here` images.
The size clauses of `kIndDenotes` are the `size` fields of K3 and the row sizes of K4, rewritten by the count equalities of section 8 (`nsortsEq`, `nparamsEq`, and per family the index and constructor counts).

**The positional arm.** `PositionalIndCorresp` in its amended form (inductive interface, "Statement amendments": each installed rule typed at `publicRuleRedexPiType` with the installed decoration) is assembled from what the full arm proves: `wf` is section 7; the counts are section 8's; `kIndDenotes` is K1 to K4; in `recursorRulesTyped` the recursor signature's reading at `.all` is G1 with G3, and each rule's `TypedRead` at `.all` at the public redex type is the second of G2's two conjuncts. `StepBlock` at `fullInd = false` is this structure with the same block, decoration, successor world and bindings, so section 11 gives `BlockArm index false h q` word for word.

## 14. Lemmas restated under the views, and what the plan depends on

The layered lemmas this plan cites about readings are stated over arena functions and `RawTerm`. As in the session theory (its table of restated lemmas), each is restated over `H`, `Cells H` and `BlockRaw H` and proved by the same induction, the only edits being the view constructors in pattern matches:

| Lemma | Source | Used in |
| --- | --- | --- |
| `exprDenotes_rename` | `layered/Layered/Check/SuppliedRecs.lean:127-141` | S1, level copy |
| `exprDenotes_peel` | `layered/Layered/Check/RecursorBridge.lean:358` | S1, literal Π prefix; section 12, `ty_shape` |
| `exprDenotes_substOne_raw_aux` | IB:6291 (private there) | S1, `openPis` |
| `exprDenotes_bindRaw_closed` | IB:4816 | S1, closing the block parameters |
| `exprDenotes_rawTerm_eq` | IB:410 | S1, one reading per raw tree |
| `exprDenotes_unique_defeq_gen` | `layered/Layered/Nbe/Sound/SpinesAndCheckRules.lean:241-452` | S2, sections 8, 9, 11 at `.all`; template of L8 |

The plan depends on the inductive interface for: the Lean definitions of `ReplaceBody`, `SpecializeMember` and `GenerateViews`, to which S1, S2 and G1 to G4 refer by name; the top-level evidence structure that collects section 12's structures with the syntactic fields; and the properties of the chosen readings listed in section 12. It takes from the interface's "Statement amendments" the discovery relation with `CopyContainerLevels` and the occurrence guards on resolved roles, the oriented-rule clause with its source-anchored IH witnesses under `TreesAtLevelsEq`, and the positional rule clause at the public redex type.
