# Admission of inductive blocks and quotients

## Goals

Goal 1, fast building and checking, and goal 5, the formal theory of Lean. The Rust kernel and the verified Lean kernel should admit the same inductive blocks and quotient declarations, for a stated reason at each step. Admission is specified on the submitted terms, so that neither implementation is the definition of the other.

The rules accept what stock exports and the supported typed-entry producers contain, within the recorded kernel deviations, and are otherwise as strict as is simple to state and prove (`kernel/README.md`, `kernel/tests/deviations.tsv`).

## Sketch

Admission takes a predecessor environment and a submitted block and returns a public package: the families, the constructors, and a generated set of recursors with their computation rules. Thirteen steps decide it, and each names the term it examines.

That is the type as written wherever stock Lean also looks at the written term (uniformity, constructor telescopes and results, nested-occurrence discovery, auxiliary keys, metadata flags), a certified weak head normal form where real declarations need one (former tails, positivity), and conversion only for shared parameter domains.

Universe levels are imported as written, compared structurally where syntax is compared and semantically where types are checked. The kernel generates every recursor type and rule. An export's recursors are claims compared structurally with the generated terms, and only the generated rules are installed. Quotient components extend a checked earlier equality package, and a fixed manifest of builtin names is enforced on both lanes.

Each step states what it supplies to the soundness argument and the real input that prevents a stricter rule.

## Builds on

Bare Rust paths are relative to `kernel/src/`, bare Lean value-kernel paths to `kernel/verification/metalean/Metalean/Checker/Value/`, and `Export/` to `kernel/verification/metalean/Metalean/Export/`. Stock Lean citations refer to `v4.35.0`, written `stock src/kernel/...` (or `stock ...`).

Static export counts use the exports of Aeneas, CompPoly, and CompStark (Lean `4.35.0`), the Lean Kernel Arena's `init` and `mathlib` exports (`4.34.1`), and a Lean `4.34.1` `Init.Prelude` export. `upstream Export.lean` refers to `leanprover/lean4export`'s `Export.lean`.

The per-block conditions M1–M8, use-site rules M9, and installed witness M10 are in `lab/ideas/kernel-soundness/nested-inductive-metatheory.md` (§1.3–§1.4), the set-model conditions in `lab/ideas/kernel-soundness/nested-inductive-consistency.md` (Admission conditions), and the soundness theorem `checkGeneralInductive_sound` in `CheckSound.lean`.

Kernel deviations include refusing indexed-family projections (covered among suite fixtures in `kernel/tests/deviations.tsv`), no `debug.skipKernelTC`, theorem opacity, polymorphic `ι`-η only at positive result sorts, and `DEPTH_LIMIT` as a physical ceiling that the configured limit can lower (`nbe.rs::DEPTH_LIMIT`, `limits.rs::recursion_limit`).

## Open questions

- Producer key fidelity. Compare pre-kernel and decoded key partitions, ordinals and restored syntax when specialization rebuilds level nodes or export erases `MData` or `let.nonDep` (`stock src/kernel/level.cpp`, `stock src/kernel/expr_eq_fn.cpp`, `upstream Export.lean`).
- Paired structural equality of complete generated types and rules, including the index domains kept from hidden former tails (§2) under substitution-based reduction versus evaluation with readback. A differing binder domain, recursive call or universe tree is visible under `eqProj`. Compare first differing nodes in the acceptance experiment.
- Source correspondence, which the positional theorem does not give: that restoration and the inverse typed field exchanges identify the submitted constructor clauses, keys and IH slots with the certified positive presentation at each actual public specialization, and that the generated public eliminator implements the installed positional operation including its ι equation (§§5, 7, 10).

  Structural comparison authenticates a supplied rule against the generator, not the generator: one that swaps two same-typed minor arguments passes a typing recheck. With this correspondence proved, no separate proof about `R₀` is needed. The executable check of each generated RHS in `R₀` is required by §10.
- Consistency at valuations where the common result level vanishes. Prove public formation correspondence and membership induction for the erased specialized container (`lab/ideas/kernel-soundness/nested-inductive-consistency.md`, Open questions and "From temporary-block checks to public clauses").

  The raw admission driver (`Raw.lean::stepRawDecl`) declines `.nested` on a nonempty `auxSorts` array when `1 ≤ L` fails, while `Check.lean::checkNestedConsistencyRes` chooses between the positive path and the zero-capable path (`checkZeroIhChildren`, `computeZeroRanks`, `verifyZeroRanks`).
- Agreement of source `only_prop` with the positional `largeElim` on admitted blocks, including potentially proof-valued recursive fields and recovery of ordinary fields from indices (`Raw.lean`, `Syntax.lean`, `stock src/kernel/inductive.cpp::elim_only_at_universe_zero`).
- Whether a well-typed, positively presented block can trigger either unsupported-fragment guard in §7. Compare each guard on matching public presentations. Passing finitely many fixtures cannot prove redundancy (`inductive.rs` (`Nested::has_own_prefix`, `Nested::group_order`), `Raw.lean` (`groupHasOwnPrefix`, `ordinaryGroupsAcyclic`)).
- For the project owner: the reserved-name policy. §13 applies the 23-name manifest to both lanes, which is what the Rust kernel does. The alternative reserves only what the quotient and literal machinery needs and leaves prelude hygiene to an axiom audit.
- For the project owner: which unsupported outcomes a release may ship while certification is incomplete (possibly-zero nested blocks in the Lean kernel, the two guards of §7), and whether the compatibility promise covers hand-built calls of the typed entry beyond what stock elaboration and the project's tests submit.

## Admission judgment, outcomes and worlds

`Admit(E, lane, D)` is a fresh safe extension on resolved terms; `lane` is typed or export. `E` retains original and installed public signatures, ordered membership, visibility and certified operations. Success returns the public formation clauses in source order, the positional translation with its typed field exchanges, the canonical visible operations, and `E₁`.

Reject malformed syntax or a failed source condition. Report an unsupported class or exhausted budget separately; neither decline certifies malformedness or well-formedness. Commit all members together.

`eqProj` compares expressions structurally after ignoring binder names and binder information, removing `MData` and clearing `let.nonDep`. Preserve all λ/Π/let domain annotations, de Bruijn variables, resolved names, argument order, literals and projection owners/indices.

Resolve level binders to positions and compare ordered level trees (§11). Resolve and validate source syntax and references before erasure. The default exporter can lose distinctions present in stock's own key comparison (`upstream Export.lean`, `stock src/kernel/expr_eq_fn.cpp`).

Use `E` for formers and shared parameter domains. For a candidate positional block `I` put `E′ := E.snoc (.inductive I)`. Stage typing means `DefeqR E′ K Γ e e A` and stage conversion means `DefeqR E′ K Γ e₁ e₂ A`, without assuming `EnvWF E′`; each rule set `K` permits all earlier head rules.

In `F`, expose only the new family names and permit only `{.indDF}` at `.here` (this is `DefeqNoRec E I`); use it for constructor signatures, dropped container arguments and positivity reductions. In `C`, also expose the constructors and permit `{.indDF, .ctorDF}` at `.here`, for recursor signatures. In `R₀`, also expose every generated recursor signature and permit `{.indDF, .ctorDF, .recrDF}` at `.here`, for typing each oriented RHS at the type of its symbolic redex.

Throughout staging disallow current source projections and all shortcuts relying on current ι, auxiliary ι, structure η or K (`kernel/verification/metalean/Metalean/Syntax/Env.lean`, `kernel/verification/metalean/Metalean/Typing/Defs.lean`). Scope reduction caches to the permitted rules. Use analogous private worlds on the expanded block.

Publish the verified reductions together. `checkGeneralInductive_sound` assumes predecessor `EnvWF`, denotation, valid acceleration and successful positional checking. Its conclusions include `InductiveBlockWF` (M1–M8), `RecBindersSmall` and a well-formed denoting extension.

Each source check below contributes evidence to the separate refinement from submitted syntax (`CheckSound.lean::checkGeneralInductive_sound`, `lab/ideas/kernel-soundness/nested-inductive-metatheory.md` §1.4).

The stage is a premise of the soundness argument for the family-only checks. The positional constituents need ordinary field and recursive-binder formation and return indices in `E` (M3, the first clause of M4, M5) and recursive-index typing in `F` (the second clause of M4).

Dropped container arguments need `F` typing and the recorded syntax restriction for M7. M8 needs the family-only IH telescope, index typings and field conversion, and model conditions 2–3 need a fixed, independent base and actual positive public formation clauses.

Typing in the full extension supplies none of these restrictions (`lab/ideas/kernel-soundness/nested-inductive-metatheory.md` §1.4 and §2.1, `lab/ideas/kernel-soundness/nested-inductive-consistency.md` Admission conditions). These premises are established by the positional check, which has its own family-only judgment (`DefeqNoRec`), and `checkGeneralInductive_sound` concludes from its success alone (`CheckSound.lean`).

The staged checks on submitted terms are the analysis that proposes the positional block and the agreement with stock and the Rust kernel; a clause about them speaks of the environment the run built from the predecessor (the predecessor extended by the new families, and then the constructors, as opaque constants) and is not a premise of `InductiveBlockWF`. No interpretation of those environments in `DefeqR E′ K` is required.

Source positivity runs in the family-only world of the expanded block, and the positional M-checks use their own restricted judgments. A reduction used to justify a fixed domain, key or public formation clause for the model must be valid at the actual dependent context with only family formation available at the new block, even if a discovery procedure proposes its representative using the full extension.

The `C` and `R₀` checks, and typing a whole constructor in `F`, enforce the source staging contract and are not further M-conditions.

Given the constituent witnesses and an independent proof that the installed operations are the canonical ones, a recheck of whole constructors, recursor signatures or oriented RHS typings in the full extension is equally sound for the positional result; stock rechecks generated recursors after installation (`stock src/kernel/inductive.cpp::check_recursors, environment::add_inductive`). Identifying the installed equation needs the proof of §10 in either case.

M9 restricts use of the canonical rules and M10 identifies the declaring prefix (`lab/ideas/kernel-soundness/nested-inductive-metatheory.md` §1.4 and Specification B).

### 1. Names and reservation

- **Rule:** Nonempty block, distinct `ps`, pairwise fresh formers, ctors, and all generated `I.rec`/`first.rec_1..N` even if omitted; no `_nested` root on names or in terms; consistent safety; safe dependencies only
- **Term examined:** Raw names and raw ASTs
- **Lean kernel (`Metalean/Checker/Value/`):** Specified in `RawDeclCertified` (`AdmitStep1Decl`, `AdmitStep1Ind` in `Admission.lean`; `RawSound.lean::RawDeclCertified`): `TableNoNested`, pairwise freshness of all formers, ctors, and generated `I.rec`/`first.rec_1..N`, permanent `.reserved` entries for omitted recursors (`Raw.lean`), safe-only acceptance, and omission closure on `kI.recDirectDeps` and submitted recursors; executable-only mixed-safety rejection vs uniform-unsafe decline (`Raw.lean`);

  `_nested` in terms excluded by `TableNoNested` + lookup rather than a separate AST scan on ordinary decl values, with lookup routed through opaque `translateExportExpr`.
- **Rust kernel (`kernel/src/`):** Reserves formers, ctors, primary `I.rec` (`inductive.rs::reserve_names, check_recursor_names`), and `first.rec_1..N` against the environment and the block's own declarations (`inductive.rs::Nested::recursor_names`); keeps omitted recursor names reserved after commit via `Environment::recursor_family`/`taken` (`env.rs`, `inductive.rs`, `parse.rs`);

  rejects `_nested` on ordinary decl names (`parse.rs`) and block names/types (`inductive.rs::reject_block_nested_names`), excluding `_nested` in other terms by the invariant that auxiliaries exist only transiently during block admission (`parse.rs`, `inductive.rs`); checks safety uniformity (`inductive.rs::check_ind_metadata, check_ctor_params`) and omission closure on RHSs (`inductive.rs::reject_omitted_reductions`).
- **Change:** None.

### 2. Formers and parameters

- **Rule:** Type each former in `E`; `np` literal `Π`s on first former and every ctor; each former equal as a type in `E` to the common telescope ending in a sort (typed WHNF exposes the binders; §2 item 3 fixes the syntax kept for §10); type and compare all candidate parameter domains by conversion in `E` at shared locals; strip verified canonical annotations on opening
- **Term examined:** First former's `np` binders as written; remaining formers/tails by WHNF in `E`
- **Lean kernel (`Metalean/Checker/Value/`):** Specified in `RawDeclCertified` (`AdmitStep2Formers` in `Admission.lean`; `RawSound.lean::RawDeclCertified`): literal `np` Πs on first former and every ctor (`Raw.lean`), raw `hasOcc = false` (`E`-scope) on written parameter domains, canonical gadget stripping (`KGadgets.detect`, `Raw.lean`), and predecessor `TypeEq` of every former and ctor parameter telescope to installed `kI.params`/`kI.indices`/`kI.level`;

  executable-only per-binder WHNF peeling on later formers and index tails (`whnfPeelFormer`, `Raw.lean`, which quotes evaluated index domains for `kI.indices`, and `generateBlockRecs` uses the literal source index domains only when the whole tail is literal, otherwise the read-back row, so a hidden binder loses the written syntax of every index domain).
- **Rust kernel (`kernel/src/`):** Literal `param_locals` on first former (`inductive.rs`); full WHNF + `unannotated` + `defeq` on later formers and index tails (`inductive.rs::unannotated, check_type_formers, type_former_telescope`); `check_ctor_param_domains` types and compares constructor parameter domains in predecessor `E` before declaring block families (`inductive.rs`).
- **Change:** Lean: keep each exposed index domain's syntax for §10 instead of the read-back row (`T : Tail` with `Tail := (i : (let X : Type := Nat; X)) → Type` generates a recursor whose index binder is `Nat`). Rust: none. Whether evaluation with readback and substitution keep the same `eqProj` syntax on real hidden index tails remains open.

### 3. Uniformity

- **Rule:** Walk whole written ctor signature (including param domains and dead `let`s): maximal `I.{ls} args` at depth `d` has positional `ls`, `d ≥ np`, `args.len ≥ np`, `args[i] = #(d-1-i)` for `i < np`, recurse into trailing args; reject own `Proj` and literal deps
- **Term examined:** Written ctor types before any reduction
- **Lean kernel (`Metalean/Checker/Value/`):** Specified in `RawDeclCertified` (`AdmitStep3Uniformity` in `Admission.lean`; `RawSound.lean::RawDeclCertified`): exact syntactic `checkUniform` (`Raw.lean`) on every original constructor, including own `Proj` and `Nat`/`String` literal support names (`Raw.lean`).
- **Rust kernel (`kernel/src/`):** Matches walk via `uniform` (`inductive.rs`), including own `Proj`, `NAT_LITERAL_NAMES`, and 10-name `STRING_LITERAL_NAMES` (`term.rs`).
- **Change:** None.

### 4. Constructor and result

- **Rule:** Type original ctor in `F` (and temporary copy in temp `F`); peel only literal outer `Π`s (`arity = np + nfields`); check candidate param domains and their conversion in `E`; written codomain is `owner.{ps} P indices` with indices free of active families and recursive fields
- **Term examined:** Literal `Π` spine and written return spine
- **Lean kernel (`Metalean/Checker/Value/`):** Specified in `RawDeclCertified` (`AdmitStep4CtorShape` plus target rec-field independence in `AdmitStep5Positivity` in `Admission.lean`; `RawSound.lean::RawDeclCertified`): types original ctors in family-only `E_F` (`checkCtorsInF`, `Raw.lean`), peels literal `Π`s (`Raw.lean`), and checks written return head, levels, arity, literal `P`, and active-free/rec-independent target indices on primary and copied ctors;

  gaps: copied ctors have per-field sorts in `E_Ftemp` (§8) and spine/independence checks rather than a separate whole-copied-ctor typing clause, target-index typing is positional M5 (`Check.lean`) without a raw thinning equation, and fast-path outer fields open without `unannotated` (`generateBlockRecs` strips outer annotations for §10, `Raw.lean`).
- **Rust kernel (`kernel/src/`):** Types original and temporary expanded ctors in `F` / temp `F` (`inductive.rs::check_ctors, Nested::check_original_ctors`), checks ctor parameter domains in `E` (`inductive.rs::check_ctor_param_domains`), peels literal `Π`s (`check.rs`, `inductive.rs::check_ctor`), opens with `unannotated`, and checks written `ind_app` and explicit `independent` on target indices (`inductive.rs`).
- **Change:** Lean: close the remaining source-level clauses if desired (whole copied-ctor typing in `E_Ftemp`, raw target-index transport, and `unannotated` opening on fast-path outer fields). Rust: none.

### 5. Positivity and exchange

- **Rule:** On expanded signatures: a clean field is ordinary; otherwise expose the head by source β, ζ, δ only (substitution, the same function in both kernels) and retest; exposed `Π` with clean domain as it stands; saturated active head with clean indices as they stand; decline on a head needing ι, projection or quotient computation; supply inverse typed field exchanges
- **Term examined:** Field domain as written and its head contracta
- **Lean kernel (`Metalean/Checker/Value/`):** Specified in `RawDeclCertified` (`AdmitStep5Positivity` in `Admission.lean`; `RawSound.lean::RawDeclCertified`): `Step5ClassifyTrace` certifies exact source `exposeHead` (β, ζ, δ by substitution, no readback, `Raw.lean`), `classifySourceFieldLoop` (`Raw.lean`), `clean(dom)` before annotation stripping, `clean(i_j)` as-is, and `E_Ftemp` conversion (`classifyFieldInFTemp`, `Raw.lean`);

  executable `isUnsupportedPosHead` (`Raw.lean`) declines earlier recursor, projection, or quotient heads as `.decline .unsupported`; builds stable `metaOrders` and thinnings (`Raw.lean`), without proving the two inverse typed field exchanges.
- **Rust kernel (`kernel/src/`):** `positive` (`inductive.rs`) implements the page loop with `expose_head` (source β, ζ, δ by substitution, no `ck.reduce` on this path) and `computed_head` (returning `Error::Unsupported`); retains source field order (no field-exchange partition).
- **Change:** Lean: prove the inverse typed field exchanges commuting with constructors, keys, minors, and ι (Open questions). Rust: none.

### 6. Nested discovery

- **Rule:** Open `np` ctor params, walk remaining written source body; at outermost `C.{ls} d_0..d_{m-1} is` with prior inductive `C` and active occ in `ds`, require `ds` closed over outer `P`, require owner-prefix ctors on all copied siblings, replace and stop (leaving `is` untouched); repeat FIFO on specialized source ctors; type dropped `ds` in `F`
- **Term examined:** Post-parameter written source bodies of primary and specialized container ctors
- **Lean kernel (`Metalean/Checker/Value/`):** Specified in `RawDeclCertified` (`AdmitStep6NestedDiscovery` in `Admission.lean`; `RawSound.lean::RawDeclCertified`): opens `np` literal params, runs syntactic source FIFO BFS on retained `st.indSources` (`runNestedDiscovery`, `Raw.lean`), checks literal parameter prefixes on copied sibling formers and owner-prefix constructors (`Admission.lean`), stops at hit keeping trailing indices, and proves sequential `DroppedArgsTypedInF` in `E_F` (`Admission.lean`, `Raw.lean`);

  does not yet identify `paramsInF` with positional `paramsForKI` or retained `indSources` with restored public syntax.
- **Rust kernel (`kernel/src/`):** Opens `np` params (`inductive.rs::param_locals, Nested::new_inner`), walks post-parameter specialized source ctors (`Nested::replace`), stops at hit keeping trailing indices, enforces owner-prefix constructors (`Nested::add_auxiliary_ctor`) and literal parameter prefixes on copied formers/ctors (`Nested::add_auxiliary`, `Nested::add_auxiliary_ctor`), and types dropped occurrences and original ctors in `F` (`Nested::check_occurrences`, `Nested::check_original_ctors`).
- **Change:** Lean: prove correspondence between `paramsInF`/`paramsForKI` and retained/restored public syntax (Open questions). Rust: none.

### 7. Keys and numbering

- **Rule:** Key `(C_id, member_ord, raw_ls, struct_ds_over_P)`; allocate all `C.all` siblings contiguously on first miss; drain FIFO; assign `first.rec_1..N`; require finite positive presentation (`group_order`/`has_own_prefix` as unsupported declines; view caps as resource declines)
- **Term examined:** Raw specialized param trees and raw level vectors
- **Lean kernel (`Metalean/Checker/Value/`):** Specified in `RawDeclCertified` (`AdmitStep7KeysAndPresentation` in `Admission.lean`; `RawSound.lean::RawDeclCertified`): raw source `RawAuxKey` (`Raw.lean`), contiguous disjoint sibling partition in `src.all` order, 256-view cap (`maxNestedViews`, `Raw.lean`, resource decline), and both conservative guards (`groupHasOwnPrefix`, `ordinaryGroupsAcyclic`, `Raw.lean`, executable `.decline .unsupported`);

  positional `checkPosFieldType`, `checkPosStateIn`, `checkPosGraph` and `discoverPosStates` (`Check.lean`) run `noRecWhnfType` under the actual local context and return `Except Bool` (`.error true` on exhausted fuel or a `NoRec` decline, `.error false` on a definite failure), and `checkNestedConsistency_sound` (`NestedSound.lean`) turns acceptance into the calculus-level certificate `I.NestedSupported E₀`;

  the correspondence of that positional presentation with the submitted public one is not established; the auxiliary checks (M6) to (M8) run in `StoreM` (`Check.lean`).
- **Rust kernel (`kernel/src/`):** Structural key (`nested_key.rs`, `inductive.rs::find_nested_key`) over raw imported levels; allocates siblings contiguously FIFO and assigns `first.rec_1..N` (`inductive.rs::Nested::recursor_names, Nested::replace`); enforces `has_own_prefix` and `group_order` (`inductive.rs`), returning plain errors rather than `Error::Unsupported`.
- **Change:** Rust: report `has_own_prefix`/`group_order` as `Error::Unsupported`. Lean: prove the correspondence of the public presentation with the positional one (Open questions).

### 8. Universes and elimination

- **Rule:** One semantic `L` for all primary and copied formers (and restored instantiated view sorts); global field disjunction `L ≡ 0 ∨ b ≤ L`; admit homogeneous nested `Prop`; `only_prop` on expanded block; `K` on singleton expanded zero-level one-ctor zero-field block
- **Term examined:** Inferred sort levels (semantic `≡` and `≤`)
- **Lean kernel (`Metalean/Checker/Value/`):** Specified in `RawDeclCertified` (`AdmitStep8Universes` in `Admission.lean`; `RawSound.lean::RawDeclCertified`): common semantic `L` across primary formers and all auxiliary views including 0-ctor views (`checkStep8AuxLevels`, `Raw.lean`), global disjunction `L ≡ 0 ∨ b ≤ L` on all primary and copied fields in `E_Ftemp` (`Raw.lean`), and supplied-recursor `levelParams.length`/`k` against `kI.largeElim`/`kI.isK` (`Raw.lean`);

  executable `.decline .nested` on a nonempty `auxSorts` array when `1 ≤ L` fails (`Raw.lean::stepRawDecl`), while in `Check.lean` positional `checkNestedConsistencyRes` uses `isPos` to choose between the positive path and the zero-capable path (`checkZeroIhChildren`, `computeZeroRanks`, `verifyZeroRanks`), `checkPosStateIn` tests `L ≤ imax L view` and `imax view L ≤ L` on states with constructors (implying `1 ≤ view ≤ L` at positive `L`, with no lower bound when `L` vanishes), and M6 is checked separately;

  source `only_prop` agreement with positional `kI.largeElim` remains open.
- **Rust kernel (`kernel/src/`):** Enforces common `L` and `level_eq(view, L)` (`inductive.rs::check_type_formers, Nested::check_container_levels`), global `L ≡ 0 ∨ b ≤ L` (`check_ctor`), expanded-block `eliminates_only_into_prop`/`k`, and the extra `index_level` check (`Nested::check_container_levels`); accepts homogeneous nested `Prop`.
- **Change:** Lean: remove `.decline .nested` on possibly-zero nested blocks once raw admission covers them, and prove source `only_prop` agrees with positional `kI.largeElim`. Rust: none (derive or separate the extra `index_level` check).

### 9. Metadata

- **Rule:** Compute `isRec` across all outer `Π` domains of expanded source ctors before positivity WHNF; `isReflexive` from literal `Π` domain with active occ; derive `all`, `cidx`, `nparams`, `nindices`, `nfields`, `numNested`, `numMotives`, `numMinors`, `k`; verify all supplied export fields; gate structure shortcuts (not primitive projections) on derived `isRec`
- **Term examined:** Expanded source ctor syntax before positivity WHNF
- **Lean kernel (`Metalean/Checker/Value/`):** Specified in `RawDeclCertified` (`AdmitStep9Metadata` in `Admission.lean`; `RawSound.lean::RawDeclCertified`): `computeIndFlags` (`Raw.lean`, post-param expanded source fields, equivalent under §2's `E`-scoped params), stores `kI.isRec` (`Syntax.lean`, `Admission.lean`), gates `KInductive.isStructure` on `I.isRec = false` (`Syntax.lean`, governing `Eval.lean`, not `.proj` in `Raw.lean`), and verifies every primary, constructor, and supplied recursor metadata field and rule `(ctor, nfields)`.
- **Rust kernel (`kernel/src/`):** Computes `isRec` across all outer `Π` domains as stock does (`has_recursive_ctor`, `inductive.rs`) and `isReflexive` on post-param fields (`inductive.rs::check_ctor`); verifies all export metadata (`inductive.rs`); gates structure shortcuts (`nbe.rs::nonrec_structure`, not primitive projections) on `!recursive`.
- **Change:** None.

### 10. Recursor types and rules

- **Rule:** Generate canonical motives, minors, IHs, types, and oriented RHSs; restore and type in `C` and `R₀`; on export require `eqProj` structural equality of both supplied rec types and rule RHSs (after positional level renaming) and install only generated rules; allow closed duplicate-free subset
- **Term examined:** Generated syntax in `C`/`R₀`; supplied export syntax by `eqProj`
- **Lean kernel (`Metalean/Checker/Value/`):** Specified in `RawDeclCertified` (`AdmitStep10RecursorGen` in `Admission.lean`; `RawSound.lean::RawDeclCertified`): generates canonical package (`generateBlockRecs`, `Raw.lean`), restores private names (`restoreExportExpr`, `Raw.lean`) and verifies primary ctor restoration, checks `_nested`-freeness, types every generated recursor in `E_C` and every generated rule RHS against its symbolic redex in `E_R0` (`checkGenRecsInCR0`, `Raw.lean`), compares supplied recursor types and ordered rule RHSs strictly by `eqProjExpr` (`checkSuppliedRecsMatchGen`, `Raw.lean`, no conversion fallback), and installs canonical positional ι;

  a level in a supplied RHS that its own record does not bind is compared by spelling and can match the generator's binder (`Raw.lean`, `Box.rec` with binder `motive_u` and a `Sort u` in a rule); formal proof that installed positional ι agrees with the generated public RHS under inverse field exchanges remains open.
- **Rust kernel (`kernel/src/`):** Generates canonical recursors, restores private names (`inductive.rs::recursor_declarations, Nested::restore_recursors`), and checks generated types and rules against symbolic redexes in `R₀` before `install_rules` (`check_computation_rules`, `recursor_rules_preserve_types`, `check_restored`); on export, requires `same_term` on the supplied recursor type and on each rule RHS, with no conversion fallback (`verify_rec`), installs `actual.d` (`declare_supplied`), and uses node/handle equality at leaves in `same_term` (on level handles as imported).
- **Change:** Rust: none; it installs the supplied records, which `same_term` has found to be the generated ones. Lean: require every level of a supplied type or RHS to resolve in its own record before comparison, and prove installed positional ι agrees with the generated public RHS under inverse field exchanges (Open questions).

### 11. Levels

- **Rule:** Import raw level trees verbatim (`0`, `param`, `succ`, `max`, `imax`) on both lanes; structural comparison for keys and generated terms; semantic `≡`/`≤` for typing; define substitution explicitly
- **Term examined:** Raw `Level` ASTs on import; valuations for typing
- **Lean kernel (`Metalean/Checker/Value/`):** Proved: preserves raw `Export.Level` trees on import (`Export/Basic.lean`), uses exact structural `levelEqPositional`/`BEq` (`Raw.lean`), implements simultaneous `instExportLevel` (`Raw.lean`) with positional unchanged-child preservation, and proves semantic valuation soundness `instExportLevel_eval` (`Admission.lean`).
- **Rust kernel (`kernel/src/`):** Imports raw `Univ::Max`/`Univ::IMax` trees verbatim (`parse.rs`), keeping smart constructors (`verified_level_store.rs`) only in internal synthesis and substitution.
- **Change:** Rust: none. Lean: none.

### 12. Quotient package

- **Rule:** Verify original safe singleton `Eq`/`Eq.refl` structurally; admit `Quot`, `Quot.mk`, `Quot.lift`, `Quot.ind` in order (`Eq` → `Quot` → `Quot.mk` → `{lift, ind}`) with exact names, arities `1,1,2,1`, and canonical `eqProj` signatures typed in `E`
- **Term examined:** Submitted original `Eq`, `Eq.refl`, and `Quot*` signatures
- **Lean kernel (`Metalean/Checker/Value/`):** Specified in `RawDeclCertified` (`AdmitStep12Quotient` in `Admission.lean`; `RawSound.lean::RawDeclCertified`): verifies original `Eq`/`Eq.refl` stored source signatures structurally (`checkEqSourceForQuot`, `Raw.lean`) alongside `KEq.isEq` (`Check.lean`), enforces prerequisite order `Eq → Quot → Quot.mk → {Quot.lift, Quot.ind}`, canonical `eqProjExpr` signatures, and sort/term typing (`Raw.lean`).
- **Rust kernel (`kernel/src/`):** Validates `Eq`, `Eq.refl`, and all four `Quot*` signatures structurally in prerequisite order (`quotient.rs`).
- **Change:** None.

### 13. Reserved builtins

- **Rule:** Enforce the 23-name manifest (kind, safety, level arity, ctor order, exact `eqProj` signature) on both lanes; gate literal and arithmetic accelerators on separate semantic witnesses at use
- **Term examined:** Declaration name, kind, safety, and written signature
- **Lean kernel (`Metalean/Checker/Value/`):** Specified in `RawDeclCertified` (`AdmitStep13ReservedBuiltins` in `Admission.lean`; `RawSound.lean::RawDeclCertified`): enforces the single-source 23-name `reservedBuiltinManifest` across all declaration kinds (`Raw.lean`), keeping literal/arithmetic accelerator activation separate (`Raw.lean`).
- **Rust kernel (`kernel/src/`):** Enforces all 23 names unconditionally across both lanes (`builtins.rs`, `quotient.rs`, `inductive.rs`) plus lazy `String` schema (`nbe/string_schema.rs`).
- **Change:** None.

## 1. Names, safety and reservation

Take a nonempty ordered list of primary families `T_0, ..., T_{m-1}` (`m ≥ 1`), an ordered list of constructors `T_s.ctors` per family, and a duplicate-free universe parameter list `ps` shared verbatim by every family and constructor.

Let `genRecNames = [T_0.rec, ..., T_{m-1}.rec, T_0.rec_1, ..., T_0.rec_N]` where `N` is the auxiliary count from §§6–7. Write `spineOf e = (h, args)` for the unique maximal application with non-application head `h` and arguments in left-to-right order.

```lean
def hasRoot (root : String) : Name → Bool
  | .str .anonymous s => s == root
  | .num .anonymous _ | .anonymous => false
  | .str p _ | .num p _ => hasRoot root p

def mentionsRoot (root : String) : Expr → Bool
  | .const n _ => hasRoot root n
  | .proj n _ s => hasRoot root n || mentionsRoot root s
  | .app f a | .lam f a | .forallE f a => mentionsRoot root f || mentionsRoot root a
  | .letE t v b => mentionsRoot root t || mentionsRoot root v || mentionsRoot root b
  | .bvar _ | .sort _ | .natLit _ | .stringLit _ => false
```

Require every family, constructor and generated recursor name to be fresh in `E` and pairwise distinct, including omitted recursors. Check the root `_nested` on all submitted declaration names and on all types, values and rule RHSs.

An implementation may meet the condition on terms by an invariant instead of a scan: submitted terms are checked closed against the environment before any auxiliary is declared, and auxiliaries are removed before the block is published, so no submitted term can resolve to one. Every dependency, including a projection owner or literal-support name, must be visible and safe in its stage.

Reject mixed safety; consistently unsafe blocks lie outside safe admission. Both kernels reject mixed safety and decline consistently unsafe blocks (`Raw.lean`, `inductive.rs`). Constructors may have any fresh name at ordinary declaration. On export, accept a duplicate-free subset of generated recursors closed under references in its generated signatures and RHSs.

An omitted recursor has no term binding. Record each omitted recursor slot and its structural name with its owning block. The name is unavailable to every fresh declaration while that placement survives. An identical replay retains the same published subset and reservations. A new placement reconstructs the omitted keys from the relocated family names and the block's omitted slots, and checks for collisions with bindings and reservations.

Rollback restores exactly the reservations of the retained placements. Name-derived lookups of `ind.rec` exist outside the kernel, one of them without a kind check (`leap/src/elab/constructions.rs`, `kernel/verification/metalean/Metalean/Meta/InductionCases.lean`), and no measured producer omits a recursor (§ Measurements).

The Lean kernel tests omission closure against the generated direct dependencies as well as submitted signatures and RHSs (`Raw.lean`); Rust tests supplied RHSs, which §10 matches structurally against the generated ones (`inductive.rs`).

**Supplies.** Freshness and stage resolution identify the intended public head. Linking that head to its actual checked prefix requires the name-table and installed-witness invariants (`RawSound.lean`, `lab/ideas/kernel-soundness/nested-inductive-metatheory.md`).

**Real input.** Ordinary constructors may lie outside their owner's namespace: `Lean.Macro.State` (`numParams = 0`) has private constructor `_private.Init.Prelude.0.Lean.Macro.State.mk` (Lean 4.34.1 `Init.Prelude` export, `stock src/Init/Prelude.lean`), and the five large exports contain 6–160 such ordinary constructors (`stock src/kernel/inductive.cpp` imposes no global prefix rule).

## 2. Former telescope and shared parameters

Let `np` be the declared shared parameter count. For each `s < m`, require `T_s.ty` under `ps` to inhabit a sort in predecessor `E` and to be equal there as a type (`TypeEq`, the transitive closure of typed equalities at sorts, `kernel/verification/metalean/Metalean/Typing/Defs.lean`) to `Π P I_s, Sort L` with exactly `nidx_s` index binders.

This typed equality is the formation rule; items 1–3 are how a kernel finds the presentation and which syntax it keeps. Define canonical annotation gadgets in `E` as safe, non-partial, 1-level-param definitions where `outParam` and `semiOutParam` have body `fun (α : Sort u) => α` and `optParam` and `autoParam` have body `fun (α : Sort u) (_ : _) => α`; `unannotated(e)` iteratively strips saturated outer head applications of verified canonical gadgets.

Rust validates the definitions; stock consumes these annotations by name and arity (`inductive.rs`, `stock src/kernel/inductive.cpp`, `stock src/Lean/Expr.lean`).

1. First former parameters (`s = 0`): Require the first `np` binders of `T_0.ty` to be literal syntactic `Π` nodes (no reduction before peeling). For each `i < np`, verify `infer_sort(a_i)` in `E` at earlier shared locals `P[0..i-1]`, open `P[i]` with domain `unannotated(a_i)`, and substitute `P[i]` into the body.
2. Later former parameters (`s > 0`): Repeatedly reduce `T_s.ty` by typed kernel WHNF in `E` (head `β`, `ζ`, transparent checked `δ`, permitted earlier `proj`/structure reduction, and earlier recursor/quotient `ι` including certified literal computation; never unfolding opaque constants or theorems) to expose each of the first `np` `Π` binders.

   For each `i < np`, check `a_i` inhabits a sort at `P[0..i-1]`, require `defeq(a_i, P[i].ty)` in `E`, and substitute `P[i]`. Exact equality with the already typed domain may reuse its witness.
3. Index telescope and final sort (all `s < m`): Continue applying typed kernel WHNF in `E` after the `np` parameters, consuming each exposed `Π` as an index binder (checking `infer_sort` on its domain and opening with `unannotated`), until WHNF yields `Sort l_s` with `l_s` valid over `ps`.

   Require the index binder count to equal `nidx_s` and require semantic equivalence `level_eq(l_s, l_0)` (§8). Set `L := l_0`. For §10, expose each hidden `Π` of the submitted tail in `E` by head reduction on the permitted rules, keep `unannotated(binding_domain)` without reducing inside it, instantiate each body with the shared parameter or a fresh index local, and abstract those locals in order.

   **Open:** whether a real hidden index tail has an unreduced redex or `let` inside an exposed domain on which stock's substitution-based WHNF (`stock src/kernel/type_checker.cpp`, `stock src/kernel/inductive.h`, substituting unreduced arguments and rebuilding levels as in §11) and evaluation with readback (`check.rs`, `Raw.lean`) keep different syntax under `eqProj`.

   The binder telescopes of recursive fields in §10 come from §5's substitution reducer and are not affected. The paired comparison of generated types settles it for the hidden tails in the measured exports. A type-equal readback of an evaluated domain is different syntax under `eqProj` (a domain `let U : Type 1 := Type; U` reads back as `Type`) and may serve only the positional check.
4. Constructor parameters. Require `np` literal Πs on each original constructor. At position `i` resolve every occurrence in its written domain in `E` at the preceding shared locals, check it inhabits a sort there, and require typed conversion in `E` to `P[i].ty` before opening the body with `P[i]`. Also type the whole constructor in `F`. Thus even a dead mention of a new family in a parameter domain fails. Copied prefixes bind the already checked `P`.

**Supplies.** The checked common telescope and the opened index telescopes provide source evidence for M1–M2. The translation must preserve their predecessor typings and the inferred result sort (`lab/ideas/kernel-soundness/nested-inductive-metatheory.md`, `CheckSound.lean`).

**Real input.** Stock peels the first former’s and every constructor’s parameter prefixes literally, uses WHNF on former tails and compares domains by conversion. Stock checks constructor types with the families installed (`stock src/kernel/inductive.cpp`). The elaborator abstracts shared section parameters on both types and constructors and can promote an index prefix (`stock src/Lean/Elab/MutualInductive.lean`).

In the five exports every shared domain had its counterpart’s expression ID except the third parameter of `CategoryTheory.Cat.FreeReflRel.mk`: `CategoryTheory.Paths #1` converts by predecessor δβ to `#1` (`mathlib.ndjson:6950517-6950518,6953330`). All those domains resolve in `E`.

Stock’s direct `addDecl` fixture also accepts the predecessor conversion `IdT Type ≡ Type` (`stock tests/elab/issue_14576_nonuniform.lean`). Some former index tails require WHNF (`stock tests/elab/2500.lean`, `mathlib.ndjson:6889617`, `compstark.ndjson:17908985`). **Open:** coverage of `E` scoping for other producers, especially pre-kernel submissions with promoted indices.

## 3. Uniformity

Walk every original constructor type `c.ty` as written (no reduction, visiting parameter domains, dead `let` types/values/bodies) with bound-variable depth `d` starting at `0`, using `natLits = {Nat, Nat.zero, Nat.succ}` and `strLits = natLits ∪ {String, String.ofList, Char, Char.ofNat, List, List.nil, List.cons}` (`term.rs`).

```lean
def checkUniform (blockNames : List Name) (nlevels : Nat) (np : Nat) : Nat → Expr → Bool
  | d, e =>
    let (hd, args) := spineOf e
    match hd with
    | .const nm us =>
      if blockNames.contains nm then
        args.length ≥ np &&
        us == (List.range nlevels).map Level.param &&
        d ≥ np &&
        (List.range np).all (fun i => args[i]? == some (.bvar (d - 1 - i))) &&
        (args.drop np).all (checkUniform blockNames nlevels np d)
      else
        args.all (checkUniform blockNames nlevels np d)
    | .lam t b | .forallE t b =>
      checkUniform blockNames nlevels np d t && checkUniform blockNames nlevels np (d + 1) b &&
      args.all (checkUniform blockNames nlevels np d)
    | .letE t v b =>
      checkUniform blockNames nlevels np d t && checkUniform blockNames nlevels np d v &&
      checkUniform blockNames nlevels np (d + 1) b && args.all (checkUniform blockNames nlevels np d)
    | .proj nm _ s =>
      !blockNames.contains nm && checkUniform blockNames nlevels np d s &&
      args.all (checkUniform blockNames nlevels np d)
    | .natLit _ => !blockNames.any natLits.contains && args.all (checkUniform blockNames nlevels np d)
    | .stringLit _ => !blockNames.any strLits.contains && args.all (checkUniform blockNames nlevels np d)
    | .bvar _ | .sort _ => args.all (checkUniform blockNames nlevels np d)
```

For a hand-built `T : Type → Type`, write `mk : Π (a : (let f : Type → Type := fun b => T b; Type)), T a`. The dead `T b` passes uniformity at depth one and its domain converts to Type in `F`. Section 2 rejects it because the written domain references `T` outside `E`. Stock’s uniformity walk tests constant occurrences; the projection-owner and literal-dependency checks are project conditions (`stock src/kernel/inductive.cpp`, `inductive.rs`).

**Supplies.** The uniformity walk constrains the syntax of primary applications, even when later reduction erases them. The shared telescope and well-scoped substitution are also needed to identify their arguments with the fixed parameters in model condition 2 (`lab/ideas/kernel-soundness/nested-inductive-consistency.md`).

**Real input.** Stock’s direct submission with `Ignore (D Nat)` as a field fails even though WHNF erases the offending occurrence; the elaborated `T.mk` reaches the kernel with `T p` in its ignored argument (`stock tests/elab/issue_14576_nonuniform.lean`, `stock src/kernel/inductive.cpp`).

## 4. Constructor telescope and result

Type every original constructor in `F` and every specialized temporary constructor in its private family-only world. Read the `np` literal parameter binders under §2, then open each remaining literal outer Π as a field with a fresh local of its `unannotated` domain. For a submitted constructor the number of fields must equal `c.nfields`; on export also check `c.induct` and `c.cidx`. Let `(hd,args) := spineOf cod` on the remaining written codomain.

- `hd = Const(owner, ls)` where `owner` is `c`'s declared family (primary `T_s` or temporary auxiliary `aux_a`), with `ls == (List.range ps.length).map Level.param` structurally (§11);
- `args.length == np + nidx(owner)` and `args[i] == P[i]` literally for every `i < np`;
- every target index `t_j = args[np + j]` (`j < nidx(owner)`) is syntactically free of all active families and earlier recursive fields (`!hasOcc active t_j` and `independent earlierRec t_j`), and types sequentially against `owner`'s index telescope (transported to the ordinary-field context `ordCtx` for the positional block).

Read the written result spine immediately and keep the identities of its locals. The test against recursive fields uses the classification of §5, which follows the expansion of §§6–7, so it is applied once the fields of the expanded block are classified, and to each private copy as well as to the original constructors.

**Supplies.** The typed result indices in the ordinary-field context are the source witnesses to transport to M5 and to the fixed output keys of model condition 2 (`Check.lean`, `lab/ideas/kernel-soundness/nested-inductive-metatheory.md`, `lab/ideas/kernel-soundness/nested-inductive-consistency.md`).

**Real input.** The indexed constructors of `MyVect` end in `MyVect α 0` and `MyVect α (n + 1)` (`stock tests/elab/print_cmd.lean`). Stock opens literal constructor Πs and checks the remaining application’s head, parameters, arity and index occurrences (`stock src/kernel/inductive.cpp`). A transparent alias hiding the constructor telescope, or a final `let` hiding the owner, fails this written-shape rule.

## 5. Field positivity and exchange

Classify the expanded fields after §§6–7 in source order. `hasOcc S e` visits the entire written tree for a constant or projection owner in `S`, or a literal whose §3 support names meet `S`. `independent xs e` excludes free occurrences of the selected locals, including in annotations. Keep `active` fixed to all expanded families during classification, and initialize `earlierRec` empty for each constructor. Write `clean(t)` for `!hasOcc active t && independent earlierRec t`.

A field that is not clean has its head exposed by one function, `exposeHead`, which is the same function in both kernels and works on metadata-stripped source terms by capture-avoiding substitution. It looks at the head of the application spine and contracts at most one of the following, reapplying the untouched trailing arguments:

- β: a head `λ` with at least one argument, contracted with its first argument;
- ζ: a head `let`, contracted with its value;
- δ: a head constant naming a safe, checked predecessor definition with a body, whatever its reducibility hint, replaced by that body at the supplied levels (§11). Theorems, opaque constants and axioms have no body here. A verified annotation gadget of §2 is such a definition, and its contraction is δ followed by one β step (`outParam`, `semiOutParam`) or two (`optParam`, `autoParam`).

The three head shapes are disjoint, so no order among the cases has to be chosen. Nothing is contracted under a binder, inside an argument, in a binder domain or in a major premise, and no evaluation with readback is used anywhere on this path, so on identical projected input trees the same source substitution and §11 level instantiation give the same contractum.

```lean
-- Start with `Δ = []` and `e = A`, the complete §6-replaced field domain, typed at its actual prefix (§§4, 8).
-- 1. If `clean(e)`: ORDINARY with domain `Π Δ, e`.
-- 2. If `exposeHead` contracts the head of `e`: replace `e` by the contractum and go to 1.
-- 3. If `e = Π x : dom, body`: require `clean(dom)` on `dom` as it stands, before annotation stripping;
--    append `x : unannotated(dom)` to `Δ`, set `e := body[x]`, go to 1.
-- 4. If `e = H.{ps} P_0..P_{np-1} i_1..i_r` with `H ∈ active`, the positional block-level vector,
--    the literal shared locals in order and `r == nidx(H)`: require `clean(i_j)` on each index as it stands;
--    RECURSIVE with telescope `Δ`, target `H` and indices `i_1..i_r`; append the field local to `earlierRec`.
-- 5. If the head of `e` is an earlier recursor, projection or quotient eliminator:
--    DECLINE as unsupported, without evaluating a major or an operand.
-- 6. Otherwise REJECT (non-positive or invalid occurrence).
```

Step 1 is tested before every contraction, so a residual that is clean at the current prefix is ordinary even when its head could compute further, and an ordinary leaf reached under peeled binders keeps them: `Π n : Nat, (let X : Type := T; Nat)` becomes `Nat → Nat`.

The same function exposes the head of a specialised container field; substituting a type family for a container parameter is where a head β-redex arises in real input. Exhausting the contraction budget is a resource decline.

The classification certificate records the contractions, the tests applied to the exposed domains and indices as they stand, and the family-only conversion from `A` to the classified presentation; existence of a convertible strictly positive representative is weaker and is satisfied by inputs this step rejects.

For every ordinary domain, recursive binder domain, recursive index and result index, supply a well-typed thinning into `ordCtx` (agreeing with weakening back to the source context). Stably partition fields into ordinary then recursive (`metaOrder`) and supply inverse typed telescope substitutions (both composites identity, commuting with constructor application, keys, minors and `ι`) for both primary and copied constructors.

§10 uses exactly this classification's telescope, indices and IH mask. Never allocate a nested view for a head exposed here.

**Supplies.** The thinned field and binder types and the typed recursive indices correspond to M3–M4. For M8, also identify each chosen IH with the actual restored public field by family-only typed conversion. The two typed permutations are needed to transport constructor formation and computation across field order (`lab/ideas/kernel-soundness/nested-inductive-metatheory.md`, `lab/ideas/kernel-soundness/nested-inductive-consistency.md`).

**Real input.** `arrow2.mk` takes a field `Nat → foo2` (`stock tests/elab/new_inductive2.lean`). A field may mention a family and be ordinary or recursive after δβ: `Ignore (T p)` with `Ignore _ := Unit` in a passing stock test (`stock tests/elab/issue_14576_nonuniform.lean`), `Skip (F (C F))` in the typed-entry test (`kernel/tests/nested_own_prefix.rs`), and `NatOf (T_OK α)` with `NatOf F := F Nat` (`stock tests/elab/inductiveParamMismatchError.lean`).

Among the safe fields of the five measured streams and the Lean 4.34.1 `Init.Prelude` export that mention an active family, none needs more than one head β, which exposes the family in two copied `Std.DTreeMap.Internal.Impl.inner` fields per affected stream (`aeneas.ndjson:784116,1142826`, `mathlib.ndjson:1300029,1303309`).

Stock exposes the head by its full WHNF, which also takes ι, projection, quotient and literal steps (`stock src/kernel/inductive.cpp`, `stock src/kernel/type_checker.cpp`). This step is stricter there: `R T` with `R X := Nat.rec (motive := fun _ => Type) X (fun _ _ => Nat) Nat.zero` is a recursive field for stock and is declined here, and so is a predicate field `Pick true T` with `Pick b P := Bool.rec (motive := fun _ => Prop) False P b`.

A static search of stock's 4,648 test sources found no passing declaration that needs such a step at the head of a field mentioning its own block; the search reads source text and does not elaborate. An occurrence erased only behind ι is the case on which evaluation with readback and stock's substitution disagree: `Nat.rec (fun _ => Type) ((Nat → (fun _ : Type => Nat) T) → T) (fun _ _ => T) Nat.zero` is rejected by stock at the exposed domain and declined here.

## 6. Nested-occurrence discovery

Initialize a FIFO queue with the primary families `T_0, ..., T_{m-1}` in declaration order. For each queued family, visit its constructors in declaration order, open the `np` shared literal parameters at `P`, and run the purely syntactic replacement walk `replace` on the remaining unreduced source body before any head reduction or field partition.

All syntax walks use the resolved source expression after removal of nonsemantic metadata. Preserve each earlier member’s installed public source syntax for later copies, including a restored constructor of an earlier nested block.

```lean
-- At node `e` (under constructor-local binders after `P`):
-- Let `(hd, args) := spineOf e`.
-- HIT iff:
--   (1) `hd = Const(C, ls)` with earlier inductive `C`, `q := C.nparams ≤ args.length`,
--       and `ls.length == C.nlevels`;
--   (2) some `d_i := args[i]` for `i < q` contains a constant naming a primary or already allocated private family.
-- On HIT:
--   - Require all `d_i` scoped using only `P` and their own internal binders; reject a free reference to a local bound since `P`.
--   - Look up or allocate `(C, ls, args.take q)` via §7, obtaining private head `auxC`.
--   - Return `auxC.{ps} P (args.drop q)` as consecutive applications and stop. Preserve the entire suffix unchanged.
-- On MISS:
--   - Rebuild from recursively visited children in order: `App(f, a)` -> `f`, `a`; `Pi/Lam(t, b)` -> `t`, `b`;
--     `Let(t, v, b)` -> `t`, `v`, `b`; `Proj(_, _, s)` -> `s`; leaves unchanged. Only binder bodies extend scope.
```

On allocation of a sibling `J`, require the structural prefix `J` on every installed public constructor name of `J`. Instantiate `J`’s installed source former and constructor types with `ls` (§11), remove their first `q` literal Πs by capture-avoiding instantiation with `ds`, and rebind outer `P`.

Retain the copied ctor’s ordinal and original public identity. Append all siblings before visiting the specialized constructor bodies. Type the copied former and its fixed index telescope, and check every restored `ds` at the earlier container’s instantiated parameter telescope in `F`, including phantom arguments. The original constructors must also type in `F` (`stock src/kernel/inductive.cpp`, `inductive.rs`).

**Supplies.** The public specialization and its family-only parameter typings contribute to M7. Each copied constructor provides the source fields to which M8’s IH-slot evidence must refer. Neither traversal nor the positional graph test establishes that the public presentation denotes the earlier container (`Check.lean`, `lab/ideas/kernel-soundness/nested-inductive-consistency.md`). Stock checks discarded arguments later, in the restored environment (`stock src/kernel/inductive.cpp`).

**Real input.** Multi-round specialization on source constructors matches `stock src/kernel/inductive.cpp`, `stock src/kernel/replace_fn.cpp`, and `stock tests/elab/print_cmd.lean` (`Option (α × MyList α)`). Stopping at a hit without visiting trailing indices matches `stock src/kernel/inductive.cpp`, `inductive.rs`, and `Raw.lean`.

Requiring owner-prefix constructors at a nested copy matches stock `v4.35.0`, where `name::replace_prefix` (`stock src/util/name.cpp`) leaves an out-of-namespace constructor unchanged at `stock src/kernel/inductive.cpp` so `m_env.check_name` (`stock src/kernel/inductive.cpp`, `stock src/kernel/environment.cpp`) rejects it; all 757 auxiliary rule rows across the five large exports satisfy owner-prefixing.

## 7. Auxiliary keys, numbering and finite presentation

Define an auxiliary member key as the tuple `(block_id(C), member_ord(C), ls, [d_0, ..., d_{m-1}])`, where `ls` is the ordered raw level vector (§11) and each `d_i` is the source parameter tree with outer parameters `P` abstracted over `P` in declaration order (under `h` internal binders, `P[i]` has index `h + np - 1 - i`), compared by `eqProj` structural equality (including structural raw-level equality, never semantic level equivalence and never `defeq`). Trailing index arguments are excluded from the key.

On a key miss for `(C, ls, ds)`, allocate all members `J_0, ..., J_{q-1}` of `C.all` contiguously in `C.all` order at the same `(ls, ds)` and register all `q` keys together before continuing the walk; subsequent hits reuse the registered private head.

Drain allocated members in strict FIFO order. The total number of allocated members (including siblings with zero constructors or omitted recursors) is `N = numNested`, and member `a` (`0 ≤ a < N`) receives public recursor name `T_0.rec_{a+1}`.

Require finite saturated discovery and a finite positive presentation of the actual public instances: at fixed outer parameters, each state has a fixed typed index telescope. Its constructor binds independent ordinary values `o` and children `Π d : Δ(p,o), X_t(k(p,o,d))`, and returns at `k₀(p,o)`.

The ordinary and branch domains and both keys are independent of varying families and child values. Include all formation fields, align each chosen IH with its child and record the correspondence to the actual earlier public specialization. The model in §8 needs this correspondence for the least auxiliary solution at each fixed candidate primary family.

`checkPosGraph` checks a positional graph; the public correspondence is an additional obligation (`Check.lean`, `lab/ideas/kernel-soundness/nested-inductive-consistency.md`). An implementation reports unsupported for either guard (the Lean kernel declines, `Raw.lean`; Rust returns plain errors from `group_order`, `inductive.rs`).

For an ordinary group (`C.numNested = 0`), test each argument `d` of `ds`: if its spine has head a member of `C.all` at any levels, and its arguments structurally equal `ds.take k` for `k < ds.length` where `k` is their count, decline. On distinct ordinary groups add `G → H` for a private family constant of `H` anywhere in a specialized constructor signature of `G`; decline on a directed cycle. These guards neither renumber views nor bound discovery (`inductive.rs`).

A cap such as 256 processed views gives a resource decline (`Raw.lean`).

**Supplies.** The ordered key map identifies each auxiliary member with one public recursor ordinal and its motive and minor positions. Finite numbering is evidence of the presentation’s index set; positivity and interpretation of its clauses require separate witnesses (`lab/ideas/kernel-soundness/nested-inductive-consistency.md`).

**Real input.** Stock prints distinct `MyList.rec_1` and `MyList.rec_2` for `Option` and `Prod` (`stock tests/elab/print_cmd.lean`). Its structural lookup, contiguous sibling insertion, FIFO and naming appear in `stock src/kernel/inductive.cpp`. The two additional Rust vetoes are exercised by `inductive.rs` and `kernel/tests/nested_own_prefix.rs`.

## 8. Universes, stored bodies and elimination

Write `eval ν l : Nat` for standard universe evaluation (`eval ν 0 = 0`, `eval ν (param i) = ν(i)`, `eval ν (S a) = eval ν a + 1`, `eval ν (Max a b) = max (eval ν a) (eval ν b)`, `eval ν (IMax a b) = if eval ν b = 0 then 0 else max (eval ν a) (eval ν b)`), `level_eq a b` for `∀ ν, eval ν a = eval ν b`, `level_le a b` for `∀ ν, eval ν a ≤ eval ν b`, and `is_not_zero l` for `∀ ν, eval ν l > 0` (syntactically: `false` on `0`/`param`, `true` on `S _`, disjunction on `Max`, right child on `IMax`, `stock src/kernel/level.cpp`).

1. Common result level: Require `level_eq(l_s, L)` for every primary former `T_s` and every temporary auxiliary former `aux_a` (including 0-constructor views), and require `level_eq(C.level{ls}, L)` for each restored view's instantiated container sort. Index domains are not bounded by `L`.
2. Global field-sort disjunction: For every complete constructor field domain `A_f : Sort b` of every primary and copied constructor, require `(level_eq L 0) ∨ (level_le b L)` globally (not the weaker pointwise `level_le (imax b L) L`, which holds at `L = u, b = 1` where neither global disjunct holds).
3. Homogeneous nested blocks. A common result level that vanishes at some or all valuations satisfies the source universe condition for `N > 0`, subject to all other source conditions. A kernel without the consistency certificate for such a block declines it as unsupported; it does not reject it.
4. Elimination universe (`only_prop`) and `K` on the expanded block: Set `only_prop := false` if `is_not_zero L`. Otherwise set `only_prop := true` iff `m + N > 1`, or `|ctors(T_0)| > 1`, or `|ctors(T_0)| == 1` and its unique constructor has a field `f` whose domain sort `b` does not satisfy `level_eq b 0` and `f` does not occur as a whole bare argument in the constructor's result application spine.

   When `only_prop = false` prepend the first unused name from `u,u_1,u_2,…` at level position 0; otherwise the motive sort is `Prop`. Set `isK := (m == 1 && N == 0 && level_eq L 0 && |ctors(T_0)| == 1 && c_0.nfields == 0)`.

**Supplies.** Homogeneity entails M6 for each nonempty view (`Check.lean`). At positive homogeneous instances the full-field bound constrains stored data and branching. To use M9 one must justify the chosen elimination mode and any field recovery.

The consistency corollary also requires genuine predecessor interpretations, fixed typed index spaces and keys, inverse field exchange, a finite strictly positive presentation matching the installed constructors and IHs, ambient and reachable stored-body smallness, and erased membership induction at valuations with `L = 0` (`lab/ideas/kernel-soundness/nested-inductive-metatheory.md`, `lab/ideas/kernel-soundness/nested-inductive-consistency.md`). Missing certification is an unsupported outcome in this specification.

**Real input.** Stock's `is_equivalent` and `is_geq` compare normalized level trees; their success implies `level_eq` and `level_le`, and the converse on admitted input is unmeasured (`stock src/kernel/level.cpp`). Homogeneity on the temporary mutual members, the global field-sort disjunction `is_geq(L, b) || normalizes_to_zero(L)`, and expanded-block `elim_only_at_universe_zero`/`init_K_target` match `stock src/kernel/inductive.cpp` and `inductive.rs`.

Homogeneous nested `Prop` is already required by the typed-entry test `s0_container_erasing_a_nested_occurrence` (`kernel/tests/nested_own_prefix.rs`). Rust's extra `index_level` check (`inductive.rs`) is not part of the model condition and should be derived from specialization or reported separately.

## 9. Metadata and record identity

Compute both flags over all consecutive outer literal Π domains of all expanded constructors, including copied siblings, before positivity WHNF. Preserve each opened domain as written; neither flag depends on an IH telescope. Use resolved constant occurrences in the domain tree. Own projection owners and literal dependencies are checked separately in §§1 and 3.

- `isRec` holds iff one such domain contains an active family constant.
- `isReflexive` holds iff one such domain is itself a literal Π and contains an active family constant. Original parameter domains have been scoped in `E` and copied prefixes bind the same `P`. Skipping exactly those domains is an equivalent implementation once that invariant is established.
- Counts and lists: `all == [T_0, ..., T_{m-1}]` on every primary family and every recursor; `numParams == np`; `numIndices` equal to its owner’s checked index count (the specialized member’s own index count on an auxiliary recursor); `ctors` lists in declaration order with the recorded `induct` owner and zero-based `cidx`; `numFields` = literal post-parameter `Π` count; `numNested == N`; `numMotives == m + N`; `numMinors == Σ_s |T_s.ctors| + Σ_a |aux_a.ctors|`; `k == isK`; `isUnsafe` uniform.

On the export lane, every supplied family, constructor, and recursor metadata field (including per-rule `(ctor, nfields)` using the container's public constructor name on auxiliary rules) must equal its derived value. The computed `isRec` bit enters single-constructor structure eligibility (`nbe.rs`, `stock src/kernel/inductive.cpp`), but submitted metadata flags are claims verified against derivation, never authority for η, projections, or reduction.

A block can have `isRec` true and no recursive field: in `T.mk : ((n : Nat) → (let X : Type := T; Nat)) → T` the clean binder peels, ζ erases the occurrence and the field is ordinary. Stock treats such a block as recursive.

Every source-visible structure shortcut (structure η in conversion, the unit-like shortcut, and expansion of a neutral major in primary or auxiliary recursor reduction) therefore requires the derived `isRec` to be false, in addition to the positional structure test; primitive projections are not gated on `isRec` (`stock src/kernel/inductive.cpp`, `stock src/kernel/type_checker.cpp`, `stock src/kernel/inductive.h`, `nbe.rs`).

**Supplies.** Verified metadata identifies the positions and arities of the public records to relate to the positional certificate. The raw certificate pins every primary, constructor and supplied recursor metadata field, both flags and the stored `isRec` (`Admission.lean`); agreement of `only_prop` with stock's generator is separate.

**Real input.** Stock scans all outer Π domains for both flags and carries the flags through restoration (`stock src/kernel/inductive.cpp`). Rust computes `isRec` across the prefix but tests `isReflexive` only after the constructor-parameter branch (`inductive.rs`). An alias `Fn X := Nat → X` can expose a Π to positivity while contributing no literal Π to `isReflexive`.

## 10. Recursor types, restoration and oriented rules

Generate the full package on the temporary block in member order `j = 0, …, m+N−1`. If `only_prop`, the motive level is `e=0` and `recLvls=ps`. Otherwise introduce fresh `elim` before `ps`, set `e=elim`, and embed all original block levels by the corresponding shift in parameter positions.

Use the §2 binders for `P` and the opened index telescopes. In the public field binders below use the original expanded, outer-annotation-stripped field domains in source order, including any independent domain that §5 later converts for the positional presentation (`stock src/kernel/inductive.cpp`).

- Motives: For each member `j` with index telescope `i` (opened with `unannotated`) and major `z : I_j.{ps} P i`, bind motive `M_j : Π i (z : I_j.{ps} P i), Sort e`.
- Minors: For each member `j` and each constructor `c` of `j` (in member then constructor order), let `f = [f_0, ..., f_{k-1}]` be `c`'s fields in source order (`unannotated` domains) and `f_{h_1}, ..., f_{h_r}` its recursive fields in relative order. Each recursive field `f_{h_q}` with certified reduced type `Π x : Δ_q, I_{t_q}.{ps} P k_q(x)` contributes induction hypothesis `IH_q : Π x : Δ_q, M_{t_q} k_q(x) (f_{h_q} x)`. Bind minor `m_{j,c} : Π f IH_1 ... IH_r, M_j resultIndices (c.{ps} P f)`.
- Recursor type: For member `j`, `genRecTy[j] := Π P M_0..M_{m+N-1} m_0..m_{nmin-1} i (z : I_j.{ps} P i), M_j i z`.
- Oriented rule RHS: For member `j` and constructor `c` of `j` (global minor index `mi`), `genRhs[j,c] := λ P M m f, m_{mi} f (λ x : Δ_1, r_{t_1}.{recLvls} P M m k_1(x) (f_{h_1} x)) ... (λ x : Δ_r, r_{t_r}.{recLvls} P M m k_r(x) (f_{h_r} x))` (with zero-binder telescopes emitting direct applications, and no extra `λ` for indices or major).
- Restoration. For a type open its leading `np` Πs, and for a rule open its leading `np` λs. Traverse the remaining term capture-avoiding. Rename a private recursor to its numbered public name, retaining its level vector. For a private family or constructor with application spine `args`, require `args.length ≥ np`; split at exactly `np` into `A` and `tail`.

  In its saved public template `C.{ls} ds` or `origCtor.{ls} ds`, substitute the restored actuals `A` simultaneously for the fixed `P`, then apply the restored `tail` in order. Traverse children on a miss and reabstract the outer locals. Restore rule labels by actual constructor owner and ordinal. Apply restoration also to expanded primary constructor types.

  Require private names absent from all installed syntax and a checked correspondence of those public types with the original submissions. Rust instantiates at the occurrence and restores the suffix (`inductive.rs`). Stock instantiates at the opened outer locals and keeps the suffix on a hit (`stock src/kernel/inductive.cpp`). **Open:** prove the two give the same projected output on generated packages, including the canonical parameter spine and suffix at every hit.

Check every restored signature in `C`. For each constructor form the symbolic redex with the canonical parameters, motives, minors, result indices and constructor major. In `R₀` infer its type and check the generated RHS applied to the corresponding parameters, motives, minors and fields at that type, without reducing this redex by a new rule.

Prove the installed ι step agrees with that RHS under the inverse field exchanges. For each supplied record validate scope and metadata, then compare its type and each ordered RHS to the restored generated terms by `eqProj`.

Identify level binder names by their positions without rebuilding level trees. Install the generated rules. Rust's `same_term` compares term constructors structurally and uses node equality at leaves, including raw imported level handles on sorts and constants (`inductive.rs`).

**Supplies.** Matching oriented rule syntax ties a supplied record to a generated operation. The generator must still establish dependent ι typing and the public computation equation (`lab/ideas/kernel-soundness/nested-inductive-consistency.md`).

With ι disabled, proof irrelevance still equates the `Or.rec` self-redex `Or.rec M l r (Or.inl a)` with `l a` at the same proposition (`stock src/Init/Prelude.lean`, `stock src/kernel/inductive.cpp`, `stock src/kernel/type_checker.cpp`).

**Real input.** The default upstream exporter reads installed `.recInfo` and serializes its type and each `rule.rhs` (`upstream Export.lean`). `Nat.rec` appears in the Lean 4.34.1 `Init.Prelude` export; a nested recursor with recursive calls to a numbered auxiliary appears in `stock tests/elab/print_cmd.lean`. These identify the producer’s terms, without establishing agreement with an independent generator.

## 11. Level representation and substitution

```lean
inductive Level where
  | zero | param (idx : Nat) | succ (l : Level) | max (a b : Level) | imax (a b : Level)
  deriving BEq   -- exact ordered structural tree equality
```

Both lanes import raw `Level` trees verbatim with zero import-time rewriting or fixed-point rejection; validate every referenced index and parameter scope before any projection. Use exact structural `BEq` on raw `Level` trees in uniformity (§3), constructor returns (§4), auxiliary keys (§7), generated recursor/rule comparison (§10), and canonical quotient/builtin signatures (§§12–13). Use semantic `level_eq` and `level_le` (§8) exclusively in typing and universe checks.

For specialization define simultaneous `instLevel σ` from the complete source level context to the target context. `0` stays `0`; `param i` returns `σ[i]` verbatim. Recurse on the children of `succ`, `max` and `imax`. If all substituted children are structurally unchanged, retain the original node.

This comparison is on positional trees, the source child read in the source context against the substituted child in the target context, so the names of universe binders play no role: under `param 0 ↦ param 0` a node `max (param 0) 0` is kept.

Otherwise build `succ a'`, `mkMax a' b'` or `mkIMax a' b'`, respectively. Apply this traversal to every `Sort` and constant level vector when specializing a term. Positional renaming of a record in §10 uses the existing positional trees. The smart-constructor clauses are from `stock src/kernel/level.cpp`; stock’s changed-path test is at `stock src/kernel/level.cpp`.

- `mkMax a b`: if `a == b` return `a`; if `a == 0` return `b`; if `b == 0` return `a`; if `b = max a _` or `max _ a` return `b` (and symmetrically for `a`); strip leading `succ`s into `(base, offset)` and if bases are structurally equal return the operand with larger offset (covering explicit numerals); else `max a b`.
- `mkIMax a b`: if `is_not_zero b` return `mkMax a b`; if `b == 0` return `0`; if `a == 0` or `a == succ 0` return `b`; if `a == b` return `a`; else `imax a b`.

**Open:** show that stock’s pointer-identity unchanged-child tests and the structural test give the same producer keys and restored terms on supported submissions. A freshly allocated but structurally identical child of a nonfixed `max` can distinguish the tests, and so can alpha-renaming the universe binder of an earlier container; include both renamings in the paired experiment.

Compare key partitions and complete operation syntax before and after export, including `MData`/`let.nonDep` erasure (`stock src/kernel/level.cpp`, `stock src/kernel/expr_eq_fn.cpp`).

**Supplies.** Structural decoding identifies source spellings. Semantic substitution requires `eval ν (instLevel σ l) = eval (fun i => eval ν σ[i]) l`, using the valuation identities of `mkMax` and `mkIMax`. This lemma does not imply preservation of structural keys (`stock src/kernel/level.cpp`, `Export/Basic.lean`).

**Real input.** `aeneas.ndjson:7190849` contains `IMax(1, param)` and `comppoly.ndjson:6758829` contains `Max(0, param)`. Stock’s Lean-level constructors permit these trees (`stock src/Lean/Level.lean`). The stored records do not identify which producer call built them. Operand order also occurs in `stock tests/elab/issue4650.lean`.

## 12. The quotient package

Admit the four quotient primitives sequentially with exact name, `QuotientKind`, freshness in `E`, duplicate-free universe binders of arities (`1, 1, 2, 1`), prerequisite chain `Eq` → `Quot` → `Quot.mk` → `{Quot.lift, Quot.ind}`, `eqProj` structural signature equality, and sort typing in `E`:

```lean
-- Prerequisite `Eq` (checked as original safe singleton 1-level 2-param 1-index 0-nested inductive in E):
--   Eq.{u}       : ∀ (α : Sort u), α → α → Prop
--   Eq.refl.{u}  : ∀ (α : Sort u) (a : α), Eq.{u} α a a
-- Four quotient primitives (writing Q := Quot.{u} α r, mk a := Quot.mk.{u} α r a):
--   Quot.{u}        [type] : ∀ (α : Sort u) (r : α → α → Prop), Sort u
--   Quot.mk.{u}     [ctor] : ∀ (α : Sort u) (r : α → α → Prop) (a : α), Q
--   Quot.lift.{u,v} [lift] : ∀ (α : Sort u) (r : α → α → Prop) (β : Sort v) (f : α → β),
--                              (∀ a b : α, r a b → Eq.{v} β (f a) (f b)) → Q → β
--   Quot.ind.{u}    [ind]  : ∀ (α : Sort u) (r : α → α → Prop) (β : Q → Prop),
--                              (∀ a : α, β (mk a)) → ∀ q : Q, β q
```

Capture the verified `Eq` and `Quot` package identity at `Quot`, require `Quot` before `Quot.mk`, and require the same package's `Quot` and `Quot.mk` before either `Quot.lift` or `Quot.ind` (even though `Quot.lift`'s type does not mention `Quot.mk`).

No user-supplied reduction rules exist; primitive reductions compute `Quot.lift ... f h (Quot.mk ... a) ≡ f a` and `Quot.ind ... h (Quot.mk ... a) ≡ h a`. The reductions retain any extra application arguments (`stock src/kernel/quot.h`).

On a root input, the kernel input that checks what a running program declares over its own imports, admit each primitive at a submitted key whose display name is that primitive's name, and read `Eq`, `Quot` and `Quot.mk` through the root's captured view (`visible_constant`: the view's copy when it routes to one, else the exact key), with the same visibility, safety, shape and canonical-formula checks (`kernel/src/quotient.rs`).

**Supplies.** The original Eq package is the source object to identify with the denoting positional `Eq.block`; `KEq.isEq_sound` requires denotation as well as a successful positional test. A quotient model additionally needs the native interpretation of that actual predecessor. Component prerequisites and term typing appear in the raw certificate (`Check.lean`, `RawSound.lean`, `lab/ideas/kernel-soundness/nested-inductive-consistency.md`).

**Real input.** Stock `v4.35.0` validates `Eq` and its sole constructor structurally (`stock src/kernel/quot.cpp`, looking up the constructor from `Eq`'s constructor list) and installs all four `Quot*` operations together (`stock src/kernel/quot.cpp`); the Leap typed and export interfaces accept component declarations subject to the prerequisite order (`declaration.rs`, `quotient.rs`, `Raw.lean`).

## 13. Reserved builtin packages

Enforce the full 23-name manifest of `builtins.rs` on every candidate declaration across both lanes (exact declaration kind, safety, universe arity, constructor names/order, and `eqProj` structural signature):

- Quotients (4 names): `Quot`, `Quot.mk`, `Quot.lift`, `Quot.ind` (§12).
- Singleton inductives and constructors (15 names, universe-monomorphic except `Eq` and `Nonempty`): `False : Prop` (0 ctors); `True : Prop` (`True.intro : True`); `Eq.{u}` and `Eq.refl.{u}` (§12); `Nat : Type` (`Nat.zero : Nat`, `Nat.succ : Nat → Nat`); `Bool : Type` (`Bool.false : Bool`, `Bool.true : Bool`); `Nonempty.{u} (α : Sort u) : Prop` (`Nonempty.intro : ∀ α, α → Nonempty.{u} α`, 1 param, 0 indices); `Iff (a b : Prop) : Prop` (`Iff.intro : ∀ a b, (a → b) → (b → a) → Iff a b`, 2 params, 0 indices).
- Axioms (4 names): `propext : ∀ a b : Prop, Iff a b → Eq.{1} Prop a b`; `Classical.choice.{u} : ∀ α : Sort u, Nonempty.{u} α → α`; `Quot.sound.{u} : ∀ (α : Sort u) (r : α → α → Prop) (a b : α), r a b → Eq.{u} (Quot.{u} α r) (Quot.mk.{u} α r a) (Quot.mk.{u} α r b)`; `Lean.trustCompiler : True`.

The quotient primitive needs genuine identities for the earlier equality package and its own components. Nat literals and native arithmetic require the Nat constructor schema and evidence for each enabled operation. Boolean-valued comparisons also require Bool and its constructor order.

String literals require the ten §3 bindings and the supported `String.ofList` body (`nbe/string_schema.rs`, `Raw.lean`, `RawSound.lean`). The remaining eleven names fix the public prelude and the signatures reported by an axiom-name audit. Axioms still require interpretations or explicit hypotheses.

**Supplies.** Manifest checks protect the declared identities and types. Acceleration validity and correspondence between active slots and named bindings remain separate premises or invariants (`CheckSound.lean`, `RawSound.lean`).

**Real input.** Stock’s negative fixture installs an axiom named `Quot.lift` and fails later during quotient initialization (`stock tests/elab_fail/kernelQuotNameCollision.lean`, `stock src/kernel/quot.cpp`). Unconditional declaration-time reservation is project policy (`builtins.rs`).

## Typed entry and export lane

The typed interface supplies ordered family and constructor signatures, `params`, `indices`, `fields`, and safety bits; `Declaration::Quotient` supplies a kind and signature. Validate handle bounds, scope, visibility, counts, and all formation rules.

Generate and publish every inductive operation, deriving ownership, ordinal and metadata. Resolve an identity containing the reserved `_leap_copy` component only if minted or resolved by the current module view. Only the export lane compares supplied recursors. Identical replay and minted `_leap_copy` identities are separate incremental-entry operations (`declaration.rs`, `parse/views.rs`).

The export decoder must enforce each required field exactly once, permit only fields of the declared format version, check integer bounds and require unique IDs per table throughout the stream. Name and level ID 0 are predefined; expression ID 0 is available.

Resolve typed backward references. Require the flat constructor records to be a bijection with the ordered family constructor lists; their physical order does not determine logical order. Check redundant metadata and the supplied closed recursor subset.

This is a decoder contract: Rust rejects duplicate universe IDs and checks inductive field sets, whereas Value’s table insertion can overwrite and its named-field parsers select required fields (`parse.rs`, `inductive.rs`, `Export/Basic.lean`). Prove agreement of both lanes on the generated package restricted to visible names; decoding and ordered IO delivery require separate refinements (`RawSound.lean`, `Export/Driver.lean`).

## Measurements and acceptance experiment

Static reads of five existing `lean4export 3.1.0` streams. Each row counts its own file, and the files share declarations (`aeneas.ndjson:1`, `comppoly.ndjson:1`, `compstark.ndjson:1`, `init.ndjson:1`, `mathlib.ndjson:1`). `Mutual primary` counts multi-primary blocks; `Aux recs / aux rows` counts supplied auxiliary recursor records and their rule rows.

`Outside` counts primary constructor names lacking their actual owner prefix. `Nonfixed` counts Max/IMax records changed by bottom-up smart reconstruction, including changes below the root. `Hidden index tail` counts formers with fewer literal leading Πs than `np + numIndices`. Producer versions and paths are in Builds on.

| Export | Blocks | Mutual primary | Nested blocks | Aux recs / aux rows | Outside | Max / IMax | Nonfixed | Supplied RHSs | Hidden index tail |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Aeneas | 4,030 | 13 | 46 | 141 / 214 | 160 | 2,593 / 532 | 2 | 6,435 | 0 |
| CompPoly | 4,048 | 13 | 42 | 127 / 187 | 114 | 9,248 / 784 | 12 | 6,086 | 0 |
| CompStark | 4,809 | 14 | 42 | 127 / 187 | 114 | 18,335 / 1,667 | 12 | 7,055 | 8 |
| Arena Init | 615 | 0 | 1 | 2 / 3 | 6 | 270 / 150 | 0 | 842 | 0 |
| Arena Mathlib | 6,798 | 14 | 38 | 112 / 166 | 95 | 35,316 / 3,229 | 26 | 9,727 | 31 |

The 757 auxiliary rule rows all have their actual owner prefix; each expected auxiliary recursor was present and nonempty. No nonfixed level was syntactically reachable from an original former, constructor, supplied recursor type or RHS in these files.

All sampled constructor parameter domains fit §2, and every nested former had a directly positive result level, so none of these streams exercises a vanishing nested result level. Every RHS had `np + numMotives + numMinors + nfields` leading λs and a body headed by a variable in the minor range.

A census of field positions in the same files and the prelude, primary and copied, finds that every safe field with an occurrence of an active family receives an induction hypothesis in the producer's rule; none is ordinary after reduction, and the computed heads among them are exposed by head β, ζ or δ alone.

The passing stock test `stock tests/elab/issue_14576_nonuniform.lean` (`Ignore (T p)` with `Ignore _ := Unit`) and the typed-entry test `kernel/tests/nested_own_prefix.rs` are the inputs that need the ordinary-after-reduction case of §5. These observations leave full type/RHS agreement, correct minor selection and field order, pre-export key fidelity and possibly-zero nested behavior unmeasured.

Pin stock, exporter and both implementations. Capture matching pre-kernel submissions and installed public records (`stock src/Lean/Elab/MutualInductive.lean`, `stock src/kernel/inductive.cpp`). Exercise `Init`, `Std`, `Lean`, full Mathlib, Arena, Aeneas, CompPoly, CompStark, stock successful and expected-error tests, and typed-only regressions.

Compare Rust typed and export entry, Lean decoded checking and byte delivery. Record denominators by producer, lane and safe/unsafe status; count accepts, source rejections, both decline classes, timeouts and internal errors. On each difference retain the first term, step and stage.

Compare constructor parameter scope, key partitions after specialization/erasure, flags, index telescopes, both field orders, complete restored types/RHSs, and every symbolic ι step. Exercise omitted names, the proof-irrelevant self-redex, malformed records, the unsupported declines of §5 and §7 and the typed nested-Prop success.

Require expected outcomes for negative controls, zero unexplained losses on supported stock-safe inputs and equal public packages on equal common input. Track recorded deviations by suite (`kernel/tests/deviations.tsv`). A corpus result measures coverage; universal producer compatibility needs a refinement theorem.
