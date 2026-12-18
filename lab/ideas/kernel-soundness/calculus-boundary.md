# The calculus boundary for a value-based Lean kernel

## Goals

**5. The formal theory of Lean.** Give each successful logical check a derivation, including checks that use a native arithmetic operation, a projection or a partially applied recursor. **1. Fast building and checking.** Both executable kernels retain compact values, closures and sharing.

## Sketch

Keep saturated logical heads and recursor-defined field projections in the calculus. Both the Lean value evaluator and its Rust refinement keep their ordinary constant spines, compact literals and primitive projection operation. The one rule adjustment beyond nested inductives is the eligibility predicate and sibling-sort motive construction for structure η.

Replacing `sort_unique` by block-wide `no_recursive` alongside declaration-level field projectability (`projectable`) covers records in `Sort u` and non-recursive mutual blocks (`all.len() > 1`, populating sibling-sort motives by `T → T` and identity minors without modifying `Defeq.etaStruct`'s premises) while ensuring every structural projection is legal after any universe substitution.

For a successful check of a safe source declaration in a checked prefix, construct a well-formed extension of the translated prefix, with the translated signature and, when supplied, a derivation for the translated body. For a successful conversion used by the checker, construct typed definitional equality at the required type, allowing the type-conversion chains of metalean.

A cached value represents a core expression up to this equality in the current context and universe substitution. A successful Rust run must refine the corresponding Lean computation, including its head classification, environment extension and observable result.

Neither obligation requires every source WHNF step to be a *single* core WHNF step. The derivation theorem gives one-way soundness for the stated translation. Equivalence with every judgment accepted by stock Lean would be a further theorem.

## Builds on

- The rule, metatheory, Lean evaluator and Rust refinement layers are specified in the [kernel verification design](../../../kernel/verification/README.md). The calculus baseline here is Result A, with the declaration interface in Specification B and the separate consistency problem in §4.1 of the [nested-inductive metatheory](nested-inductive-metatheory.md).
- Metalean citations below are relative to `kernel/verification/metalean/Metalean/`. Lean citations use [leanprover/lean4 v4.36.0-rc2](https://github.com/leanprover/lean4/tree/v4.36.0-rc2). Leap citations include the `kernel/src/` prefix.

## Open questions

### Projection and η coverage

Can every successful projection in the target kernel supply a well-typed selector and every successful data η supply a structural witness?

Formalise the dependent selector first for `Masked`, `Tree` and `Wrapper` below, then for a nested view of an earlier nested block, and mechanize generalized non-recursive mutual `IsStructure` / `Defeq.etaStruct` (block-wide `no_recursive` without `sort_unique`, using constant `T → T` sibling motives and identity minors) across syntax, typing, domain soundness, and set semantics.
- **Does every accepted constructor admit the required telescope exchange?** Construct the forward and inverse substitutions for a constructor with fields `(n : Nat) (child : T) (i : Fin (n+1))` and for an auxiliary view of a previously nested container. Test return indices separately. Record the first field, index or reduced type for which strengthening fails.
- **Which arithmetic authorizations transport to the actual prelude?** Compare the exact declaration dependencies of one small operation and one fuel- or bitwise-defined operation with metalean's proven reduction equations. A structural match of stored bodies needs a theorem transporting those equations. For example, a transparent definition `fun _ _ : Nat => 0` at the expected addition type does not authorize native addition.
### Consistency for nested blocks

The set interpretation must construct small, strictly positive nested families and validate their dependent eliminators. Result A proves inversion, unique typing and subject reduction under weaker conditions.

The negative-container example in §2.2 of the nested-inductive metatheory derives a closed proof of `False` under those weaker conditions. First construct the set interpretation and dependent eliminator for `Tree` with a `List Tree` field, then identify the positivity and size assumptions needed to generalize it.

## What a boundary proof buys

For each derived feature below, use core typing, substitution, congruence and computation to establish its translation once. Then `TypeEq.sort_inj`, `TypeEq.forallE_inj`, `Defeq.ind_inj` and `TypeEq.quot_inj` apply to the translated types. `Defeq.uniqTy` and `TypeEq.sort_uniq` apply to their typings. A typed source step needs a derivation between its translated endpoints at the input type.

Use `WHRed.defeq` and `WHRedS.defeq` for core steps, `WHRed.klike_defeq` for a recovered proof constructor, and typed congruence, symmetry and transitivity for a computation that expands into several equalities. This costs no extra clause in core inversion, unique typing, subject reduction, domain soundness or set soundness beyond the nested extension.

It does cost a simulation lemma for each operation and coherence of translation under substitution, universe instantiation and extension of the declaration prefix. A failed conversion need not establish definitional inequality for acceptance soundness. See `Metatheory/{Injectivity,Unique,SubjectReduction}.lean`, `Typing/{Map,InstLevel,Substitution}.lean`, `Semantics/{Soundness,Inversion}.lean`, `SetSemantics/{Soundness,Consistency/Main}.lean`.

Do not put a second tree-rewriting evaluator in front of Rust to obtain these lemmas. Define the interpretation of a closure by its body under the simultaneous interpretation of its environment. Interpret a neutral by its head and ordered sequence of applications and projections.

Relate a cached successful inference to the same environment prefix, expression, locals, universe arguments and checking mode for which it was established. An inference that skips argument checks needs their typing from its caller. A cached reduction needs both a typed source and an equality to the represented result when used in conversion.

Sharing, pointer tests and reused arena slots belong to the refinement proof. The Lean evaluator can implement the same decisions with values and maps. See leap `kernel/src/nbe.rs` (`eval`, `apply_elims`, `whnf`, `step`, `infer`, `conv_eta`), `kernel/src/nbe/reduction.rs`, metalean `Checker/Fast/{FExpr,Infer}.lean` provides precedents for separating executable and logical expressions.

## Literals and accelerated arithmetic

**Natural literals.** Interpret a numeral by `N(0) = Nat.zero`, `N(k+1) = Nat.succ (N(k))` at the resolved Nat block. The value evaluator stores the natural in binary, exposes one constructor layer when a recursor or conversion needs it and relates that observation to the equation for `N`. Check the declaration bindings and result type in the prefix. A numeral introduces dependencies on those bindings even though its input syntax contains no constants.

A primitive literal rule would need an environment-indexed typing rule, congruence and a constructor-observation equation. Core induction, unique typing and WHNF subject reduction would gain cases. The domain interpretation would have to produce the canonical constructor observation and its fixedness, and the set interpretation the corresponding element of the interpreted Nat inductive.

The type-code inversion conclusions themselves need no new code. The derived implementation already has `Expr.natLit` and `Expr.natLit_typed`. Use them. See Lean `src/kernel/type_checker.cpp`, `src/kernel/inductive.cpp` (`nat_lit_to_constructor`), `src/kernel/inductive.h`, leap `kernel/src/{builtins.rs,term.rs,nbe.rs}`, metalean `Checker/Acceleration/{Literal,LiteralTyping}.lean`.

**Strings.** Interpret a valid string as `String.ofList` applied to the `List.{0} Char` of `Char.ofNat (N(codepoint))` in scalar order. This preserves the empty string, multibyte scalars and embedded zero. No Unicode normalization is part of the equation. In the pinned Lean prelude `String.ofList` is a definition and the String constructor is `String.ofByteArray`.

At a recursor or field observation the evaluator may still have to unfold or reduce the expansion. Rust iterates `text.chars().rev()` to build the same list. Its schema shortcut and its checked typing of individual expansions have different preconditions. An unsupported fast observation may stay stuck even when the expansion typechecks.

Prove that an accepted literal has a translated expansion of type String, and simulate each observation that actually fires. For comparisons, equal literal contents give reflexivity of expansions. Distinct representations cannot justify a positive equality unless the conversion path supplies it.

The alternative of primitive strings has the same proof costs as primitive naturals and adds coherence between Unicode decoding, the installed library representation, projections and recursor computation in both models. Use the derived string even if the executable value remains a UTF-8 string.

Metalean's generic `strLit_typed` concludes the instantiated result type of the resolved function. Identify that type with String. See Lean `src/kernel/inductive.cpp` (`string_lit_to_constructor`), `src/kernel/type_checker.cpp`, `src/Init/Prelude.lean`, leap `kernel/src/nbe.rs`, `kernel/src/nbe/string_schema.rs::supported`, `kernel/src/ingest.rs`, metalean `Checker/Acceleration/{Literal,LiteralTyping}.lean`, `Checker/Fast/FExpr.lean::strLitExpand`. The slow translator declines both literal forms in `Frontend/Translate.lean`.

**Arithmetic.** In addition to successor, stock Lean accelerates `add, sub, mul, pow, gcd, mod, div, beq, ble, land, lor, xor, shiftLeft, shiftRight` on natural arguments. Rust recognizes the fourteen binary names, checks the shape of the application and authorizes the transparent definition by checking its equation schemas ([`native-equations.md`](native-equations.md)), then computes with `BigUint` or returns a Bool constructor. A shared name and type alone prove nothing about its body.

For every enabled numeric op prove `op (N a) (N b) ≡ N (f a b) : Nat`, and for predicates the version at Bool. Lift through argument conversion in a typed spine. These must be **definitional** equations for the installed definitions. A propositional spec of gcd or agreement in the set model cannot authorize kernel conversion.

Reuse metalean's `NatOpEq`, `BoolOpEq`, their `ofClosed` and `map` lemmas and the per-operation verifiers. Prove that *Rust's* structural authorization entails the matching rule for the translated prefix, including copied names, dependencies and recursor bodies, and that the native operation implements the mathematical function.

Include truncated subtraction, `a/0 = 0`, `a%0 = a`, `0^0 = 1`, oversized shifts and the Boolean return heads. A resource refusal proves no equality. Simulate the ordinary unfolding on a declined shortcut. Primitive arithmetic equations would instead bind these meanings to the logical environment and add semantic equality obligations for each operation in both models, plus WHNF preservation and typing cases for the new computation rules.

Keep the shortcuts in both value evaluators. See Lean `src/kernel/type_checker.cpp`, leap `kernel/src/native.rs`, `kernel/src/nbe.rs`, metalean `Checker/Acceleration/Operations.lean`, `Checker/Fast/Acceleration/{Verify,Add,Div,Mod,Gcd,Bitwise,ShiftRight}.lean`, `Checker/Fast/Reduce.lean::foldOp`.

## Constant heads, spines and field order

**Partially applied heads.** Lean represents an inductive former, constructor, primary or auxiliary recursor, or quotient operation by a constant with universe arguments and an ordinary application spine. Recursor reduction requires the major slot and reapplies trailing arguments to the result.

Rust resolves the constant to a class and accumulates eliminations. Keep metalean's logical `.ind`, `.ctor`, `.recr` and quotient nodes saturated. At a bare head give the closed λ-telescope whose body is the saturated node on its variables. With a supplied prefix instantiate the dependent domains of the remaining binders.

At saturation one may emit the node directly. Apply extra arguments to its result. Prove agreement of the two descriptions by iterated typed β, weakening and substitution. At a neutral function comparison use typed function η where needed. This works for zero binders, abstraction over a partial application, an applied result that is itself a function and undersaturated minor arguments.

Preserve universe arity, including the presence or absence of the motive universe. A public auxiliary recursor denotes the outer block's component with its specialized older major type. It is not the earlier container's own recursor. Resolve the external names in a prefix-indexed table, also for quotient constants.

Keep constant heads and spines in the Lean/Rust evaluators. The λ-telescope belongs to their interpretation. See Lean `src/kernel/type_checker.cpp`, `src/kernel/inductive.h`, `src/kernel/inductive.cpp`, leap `kernel/src/nbe.rs`, metalean `Syntax/Expr.lean`, `Frontend/Translate.lean::indTerm, ctorTerm, recrTerm, quotTerm, saturate, translateSpecial`.

Taking named partial heads into the calculus would change `Expr` and lookup at inductive and quotient signatures, all application judgments and the statement or supporting spine lemmas of family and quotient injectivity. Unique typing needs head-and-spine inversion. Subject reduction needs head-specific arity, substitution, residual applications and frame lemmas.

The domain model must relate a partially applied semantic function to the existing code, constructor, or recursor fixed point at saturation. The set model must curry its constructor and eliminator operations and prove corresponding application equations. A naming table and the link from the runtime declaration to its rule are still necessary. There is no such logical benefit to changing the heads for the value evaluator.

**Interleaved fields.** Keep source constructor and minor order in both evaluators. In the derivation, use the stable partition of external positions into ordinary positions followed by recursive positions. Record both directions of that finite bijection. For the example `n, child, i`, the internal order is `n, i, child`.

A source minor is adapted by `fun n i child ih => minor n child i ih`. Inductively construct a typed context exchange, not just a vector permutation. Each ordinary domain must have an equal representative weakened from parameters and *earlier ordinary fields*. Each recursive binder telescope and recursive target indices must factor through the allowed parameter/ordinary-field context, with its local Π binders for the indices.

The constructor return indices must factor through parameters and ordinary fields. Prove the two substitutions compose to identity on variables, hence on every term by substitution composition. This transports the telescope, return indices, partial constructor, minor, and source iota rule. In an auxiliary view, first specialize the container's **public** fields, then lift the exchange through each IH telescope.

An IH selects its public field by the position map. An ordinary field of the container can have an IH in the view. Preserve the ordered list of slots independently of the permutation of fields. The same map translates a projection number. See metalean `Syntax/Inductive/{Basic,Ctor,RecField,Iota}.lean`, `Frontend/{Inductive,Translate}.lean`, nested-inductive metatheory §1.2 and Lemmas 3.3–3.3b.

Lean scans the public telescope in order and appends IHs after the fields. Its positivity and constructor-result checks are separate from field exchange. Rust's safe field classifier explicitly checks independence of earlier recursive locals, including after certified head reduction.

Its result-head check checks the result family, parameters and occurrences of the block in index syntax. That check alone does not produce strengthening of result indices through ordinary fields. Establish each factorization as part of translation. If a conversion removes a dependency, transport along the typed conversion before exchanging. If a surviving dependency is essential, the partition interface does not cover that declaration.

Generalizing the calculus to an arbitrary dependent field telescope would change signatures, constructor/recursor/iota typing and their syntactic inversion, uniqueness and preservation cases. In the domain proof `ctorTypeFn` reads only the predecessor-scoped ordinary telescope.

An ordinary field depending on a recursive child invalidates that rank/decoding argument. Merely storing the old order is insufficient. The set model would also need a well-founded specification of such dependent constructor payloads and their recursion.

Keep the partition and require the factorization until there is evidence of a needed larger class. See Lean `src/kernel/inductive.cpp`, leap `kernel/src/inductive.rs`, metalean `Typing/Inductive.lean::Inductive.ctorTypeFn`, `Semantics/Interpretation/Inductive.lean::Expr.measure_ind_ctorTypeFn`, `SetSemantics/Environment/Inductive/Constructor.lean`.

## Projections

Both kernels infer a projection from the public constructor telescope. Stock `infer_proj` checks the owner name, a single constructor, saturation at parameters and indices, and the field position. Rust additionally requires zero indices. Both allow recursive owners. Rust reads a matching saturated constructor or appends `Elim::Proj` to a neutral value.

For a proof-valued owner both check that the selected field is a proof and that earlier projections needed while traversing the remaining telescope are legal. For example, for `mk : (n : Nat) → P → Fin (n+1) → Masked P` with `Masked P : Prop`, the second field’s own type is independent of n. The primitive check still encounters n in the remaining telescope and refuses to traverse it.

Deriving the second selector is sound even if a source checker declines it. Stock also permits an indexed owner such as `J : Nat → Type | mk (n : Nat) : J n`. Rust rejects that projection. Metalean’s fast and slow projection translators implement narrower shape tests than the general construction below. See Lean `src/kernel/type_checker.cpp`, leap `kernel/src/nbe.rs`, metalean `Checker/Slow/Projection.lean`, `Checker/Fast/Translate.lean`.

**Derived selector.** Let v be the sort level of field j’s full public type after specialization, and w the owner’s instantiated sort level. Establish `v ≤ imax v w` for the selected field and for each preceding field whose projection is used. The right disjunct of `I.RecAllowed ls v` is exactly this inequality, and `RecAllowed.zero` always permits a proof-valued motive.

For a variable major x, form the j-th field type by substituting the actual parameters and the needed preceding selectors on x, strengthening away unused binders. Abstract over the indices, when present in the motive telescope, and x. The selected constructor minor returns its j-th public variable, weakened across the remaining fields and IHs.

Induction on j supplies the earlier constructor equations. Substitution and conversion then give that variable the motive’s type at the constructed major. Recursor formation types the selector, and iota followed by typed β computes its value on a constructor. Prove congruence for convertible parameter tuples and majors, and naturality under head renaming, term substitution and level instantiation.

An actual source projection obligation uses the core’s `RecAllowed` even when the exported recursor has a fixed elimination universe. See metalean `Syntax/Inductive/LargeElimination.lean`, `Syntax/Structure.lean`, `Typing/Defs.lean`, `Typing/Structure.lean`, nested-inductive metatheory §§1.2–1.4 and Lemma 3.3.

Every sibling or auxiliary component needs a motive at the same universe v and a minor for each public branch. Seed the logical prefix with an ordinary, closed modeled singleton `PUnit.{v} : Sort v` before translating source extensions. For unused components take the constant motive with this value and minors returning `PUnit.unit` under all required binders. This works at zero and open universes. Its internal head is independent of the source name table.

For `Tree : Type | node : List Tree → Tree`, take primary motive `fun _ => List Tree`, list motive `fun _ => PUnit.{1}`, primary minor `fun xs _ih => xs`, and constant-unit nil and cons minors. The selector sends `Tree.node xs` to xs.

For `Masked (P : Prop) : Prop | mk : Nat → P → Masked P`, take motive `fun _ => P` and minor `fun _ hp => hp`. This returns the proof without projecting the Nat. For `Wrapper.{u} (A : Sort u) : Sort u | mk : A → Wrapper A`, use motive `fun _ => A` and minor `fun a => a`, licensed by `u ≤ imax u u`.

The previously established structural special case is `IsStructure.projTerm`. General recursive, mutual and nested selectors require the field induction above. See Lean `src/Init/Prelude.lean` (declaration of `PUnit`), metalean `Checker/Slow/Projection.lean`, `Typing/Structure.lean`, nested-inductive metatheory Lemmas 3.3–3.3b.

**The guard on a nested recursive field.** If the field type is `Π Δ, C qs is`, its level is the iterated imax of the levels of Δ into the instantiated level of **C**. An auxiliary C may be an earlier family at a different level from the outer family.

Consider `B (P : Prop) : Type | stop : B P | more : P → B P` followed by `T : Prop | node : B T → T`. The view has an IH on the payload of `more`. The relevance-domination condition (M6) holds in its specified direction, from outer relevance to view relevance.

Yet the public field of `node` lives in Type, and its projection guard would be `1 ≤ imax 1 0 = 0`, which fails. Indeed let `z := node B.stop` and `s := node (B.more z)`. Proof irrelevance gives `z ≡ s : T`. Projection congruence and constructor β for a data selector would give `B.stop ≡ B.more z : B T`.

An ordinary eliminator on B sends these to True and False, respectively. This is a test of the certified calculus, irrespective of the source kernel’s more restrictive view-universe checks. Apply projectability to each actual full field type. It is a guard for selection, independently of the structural predicate used for η. See metalean `Typing/Defs.lean`, nested-inductive metatheory §1.3, Lemma 1.5, (M4), (M6) and the `PropBox` example, leap `kernel/src/nbe.rs`.

A primitive logical projection gives a short neutral term and a direct constructor step. Fully inlining dependent recursor selectors can give an exponential tree when each field type mentions all earlier fields. Use named selector definitions and computation lemmas in the proof.

Both evaluators keep the compact projection node. A primitive would require a projection frame, dependent congruence, inversion for projection typing, and alignment of parameter tuples and majors for uniqueness and subject reduction. The domain already has pullback, directedness and constructor β for `RawValue.proj`.

Typed soundness still needs fixedness at the dependent result type and its label for an arbitrary major. The set model would need membership and extraction for ordinary and recursive payloads and recovery of legal proof fields in a squashed carrier.

With a derived selector these obligations follow from the corresponding recursor rules once available in each model. Source-to-core simulation supplies the extra induction on fields. Aeneas refinement follows the same executable field-read and neutral-spine cases with either logical representation. See metalean `Semantics/Domain/Constructors.lean`, `SetSemantics/Environment/Inductive/Rules/EtaStruct.lean`, leap `kernel/src/nbe.rs`.

## Structure η

For a neutral `x : Wrapper.{u} A`, the equality `Wrapper.mk (select x) ≡ x` needs a reconstruction law. The selector computation applies when the major is visibly a constructor. Stock and Rust conversion compare a saturated constructor against the projections of a term of the same type.

Both shape tests use a nonrecursive block flag, one constructor and zero indices. In recursor reduction, stock’s `to_cnstr_when_structure` skips propositional instances. Rust’s `structure_eta` has a data path guarded by positivity at the declaration or instance, and a narrow proof-only `And` path.

Its `conv_structure_eta` and `conv_unit` have their own common-type tests. These are distinct uses of the same equality rule. See Lean `src/kernel/inductive.cpp` (`is_non_rec_structure`, `is_rec`), `src/kernel/type_checker.cpp`, `src/kernel/inductive.h`, leap `kernel/src/nbe.rs`.

**Declare projectability once per structural sort.** Replace `sort_unique` by block-wide `no_recursive` (`∀ s' c', IsEmpty (Fin (ι.ctors s' c').nrecFields)`), and keep `ctor_unique`, `no_indices`, the nested extension’s `no_nested` (`ι.nnested = 0`), and declaration-level `projectable` (`Syntax/Structure.lean`) per primary sort `s : Fin ι.nsorts`.

```lean
projectable (f : Fin (ι.ctors s c).nfields) :
  ((I.ctors s c).ordinary f).level ≤
    Level.imax ((I.ctors s c).ordinary f).level I.level
```

Write v for a stored field level and w for `I.level`. By `Level.le_imax_iff`, `v ≤ imax v w` is equivalent to `∀ ν, w.eval ν = 0 → v.eval ν = 0`. When w evaluates to zero the right side of the inequality is zero. When w evaluates positively it is the maximum of the two values.

For any universe substitution ls, compose a valuation with ls to obtain `v{ls} ≤ imax v{ls} w{ls}`. Conversely, the inequality for **all** substitutions implies the declaration condition by identity substitution. Testing just **one** occurrence is weaker. Take v = 1 and w = u. The test passes at u = 1 and fails at u = 0. Unrestricted ordinary-field formation (M3) in Result A admits exactly this distinction.

A head-wide witness fits `CtorHead.IsStructural E head`, which takes no levels and controls the presence of field names and the ordering of bottom constructor observations. Attaching an occurrence-specific guard only to the last η rule would leave those earlier model decisions without a common classifier. See `Level/Quot/Order.lean`, `Level/Quot/Basic.lean::Level.eval_inst, Level.ext`, `Semantics/Basis/{Shape,Order}.lean`, `Semantics/Syntax/Projection.lean`.

Every old structural witness satisfies the new condition. If `1 ≤ I.level`, the zero-carrier premise is impossible. In the singleton branch, eligibility says each ordinary field is in Prop or occurs as a return index, and `no_indices` rules out the latter. The converse fails for `Wrapper`. Its field and carrier both have level u, although the carrier can be zero and the field need not be identically zero.

At the pinned stock and Rust field-formation checks, a result level that is not identically zero requires each field universe to be bounded by it. This entails the declaration-wide projectability inequality and covers open as well as positive instances of `Wrapper`.

For an identically propositional declaration with hidden data, proof comparison uses `Defeq.proofIrrel`. An `And` major can be rebuilt from its two legal proof projections and replaced by that proof constructor under recursor congruence and iota.

For an eligible field-free data record, both terms rebuild to the same constructor at the same parameters, so two applications of η give their equality. This includes `PUnit.{u}`, whose field condition is vacuous. See `Syntax/Inductive/LargeElimination.lean`, `Typing/Defs.lean`, Lean `src/kernel/inductive.cpp` (`check_constructors`), leap `kernel/src/inductive.rs` (`check_ctor`), `kernel/src/nbe.rs`.

Replace `sort_unique` in `IsStructure` by block-wide `no_recursive : ∀ s' c', IsEmpty (Fin (ι.ctors s' c').nrecFields)` so that `Defeq.etaStruct` covers non-recursive mutual blocks (`all.len() > 1`, `ι.nnested = 0`) directly, matching stock Lean 4's `is_structure_like` / `isNonRecStructure` and `leap`'s `nonrec_structure` (`kernel/src/env.rs`, `kernel/src/inductive.rs` `has_recursive_ctor`, `kernel/src/nbe.rs::nonrec_structure`).

When a mutual block contains no recursive constructors, each sort `s` with a unique constructor (`ctor_unique`), zero indices (`no_indices`), and `projectable` fields admits η for conversion, the field-free shortcut, and neutral-major expansion without restricting Rust;

if any sibling sort has a recursive constructor, block-wide `no_recursive` fails and the block-wide recursive flag is `true` in both stock Lean and Rust, so `nonrec_structure` is `false` (and `RawTyped.ctor` in `Semantics/Soundness/Rules/Inductive.lean` retains nonstructural child targets for every direct recursive field without `sort_unique`).

`IsStructure.projection` (`Syntax/Structure.lean`) must supply a motive and minors for each sibling sort `other ≠ s` at the elimination level `u = ((I.ctors s c).ordinary f).level{ls}`, which can be a universe variable, so no closed type serves.

Because the field type `T = projType h η ls ps f maj` is already typed in the outer context `Γ` at `Sort u` (`Typing/Structure.lean`, `Semantics/Soundness/Structure/Fields.lean`), populate each sibling sort `other ≠ s` with the constant motive `T.wkN k → T.wkN k` (in `Sort (imax u u) = Sort u` by `Level.ext`, `Level/Quot/Basic.lean`) and each sibling constructor with the constant identity minor `fun x : T.wkN m => x`.

This requires no `PUnit` witness head, leaves `Defeq.etaStruct`'s premises unchanged, preserves structure η in environments without `PUnit`, keeps `projectionMotives`/`projectionCases` independent of `maj` at `.inl s` (and syntactically unchanged when `ι.nsorts = 1`), and preserves `projection_subst`, `projTerm_substCongr`, and `projTerm_congr` because `T` commutes with substitution along `(ps, maj)`.

(An alternative if `maj`-dependent sibling motives encounter friction during mechanization parameterizes `IsStructure.{projection, projType, projTerm, rebuildTerm}` and `Defeq.etaStruct` by a `PUnit` witness head `ηU : Head ζ (.inductive PUnit.sig)` with `(E.get ηU).block = PUnit.block`, using constant `PUnit.{u}` motives and `PUnit.unit` minors on sibling sorts; that form restricts structure η to environments containing `PUnit`, which every world of the end statement satisfies through its seed.)

In the set model (`SetSemantics/Environment/Inductive/Rules/EtaStruct.lean`), generalization is sound without `sort_unique`:

- (1) in `ctorResult_of_mem_sortValue`, every element of `sortValue s vps vis = propSet level (fibreOp (block vps) (sortKey s.val (encode vis)))` unpacks via `mem_indOp` to `(s₁, c₁, vargs)` with target key `sortKey s.val (encode vis)`, so `sortKey_injective` (`SetSemantics/Consistency/Inductive.lean`) forces `s₁ = s` directly from fibre membership even when `ι.nsorts > 1` and sibling sorts have arbitrary constructors or indices, after which `ctor_unique` forces `c₁ = c` and `no_recursive` forces empty recursive tail;

(2) in `projTerm_denotes_field`, because `(s, c)` has empty recursive support, `recGraph_iota_of_empty` (`SetSemantics/Inductive/Recursion.lean`) evaluates `recLeaf` directly to field `vfds f` without touching any sibling sort `other ≠ s`; and (3) `etaStructRuleSound` closes in both the zero-level (`propSet 0` squash) and positive-level reconstruction branches.

A previously installed structural container used as a view is still tested at its own public head, and ordinary projections from recursive or multi-sort blocks continue to use `canonicalProjTerm`. See leap `kernel/src/{env,inductive,nbe}.rs`, `Syntax/Structure.lean`, `SetSemantics/Environment/Inductive/Rules/EtaStruct.lean`.

### Implementation footprint of the η rule

#### 1. Witness and derived typing

In `Syntax/Structure.lean` keep `no_nested` and `projectable` (replacing `sort_unique` by block-wide `no_recursive` and keeping `IsStructure.map` preserving stored levels), and populate sibling-sort motives (`other ≠ s`) in `projection` by constant `T.wkN k → T.wkN k` (at `Sort (imax u u) = Sort u`) and sibling minors by constant identity `fun x : T.wkN m => x` where `T = projType h η ls ps f maj`.

Thread `maj` into `projectionMotives` and `projectionCases` (unused at `.inl s`, leaving `projectionMotives_self`, `projectionCases_self`, and single-sort terms unchanged). The prefix transport `Env.IsStructure.map` and `projTerm_map` transport the witness directly.

`recAllowed_field h ls f : I.RecAllowed ls (((I.ctors s c).ordinary f).level{ls})` and the instantiated zero implication `ordinaryLevel_inst_eq_zero_of_eq_zero` supply field-specific elimination and relevance (if `w{ls} = 0`, every valuation of `v{ls}` is zero by projectability, hence `v{ls} = 0` by level extensionality; the old conclusion `v = 0` fails for `Wrapper` at u = 0).

In `Typing/Structure.lean`, discharge sibling sorts `other ≠ s` in `projection_spec` from `hbody : E[Γ] ⊢ T : .sort u`, `Level.imax u u = u`, and `Ctx.lam_applyFamily` beta reduction of constant sibling motives.

`Defeq.etaStruct` keeps its exact constructor and premises; the projection equations in `Syntax/Structure/Projection.lean`, the η branches of `Typing/{Defs,Inversion,Map,InstLevel,Substitution}.lean`, and structural reduction in `Metatheory/SubjectReduction.lean` require no extra witness head.
#### 2. Deciding the witness

In `Decide.lean`, replace the `∀ other : Fin ι.nsorts, other = s` conjunct by finite universal quantification over block-wide `no_recursive` (`∀ s' c', ∀ _ : Fin (ι.ctors s' c').nrecFields, False`), alongside `ctor_unique`, `no_indices`, `no_nested`, and `projectable`.

In `Checker/Fast/Inductive.lean`, update `FInductive.isStructure` and `FInductive.Denotes.isStructure` to replace `fI.ctors.size == 1` by block-wide `fI.ctors.all (·.all (·.recursive.size == 0))` while checking per-sort unique constructor, zero indices, and field projectability in the declaration’s level context, using the existing level checking and order machinery.

The slow callers in `Checker/Slow/{Projection,Infer,Eta}.lean` and fast callers in `Checker/Fast/{Infer,Translate,WF}.lean` consume the revised classification with unchanged `Defeq.etaStruct` signatures. The value checker in `Checker/Value/{Helpers,Soundness}.lean` reads a structural block at sort 0 and takes `ι.nsorts = 1` from `sort_unique`; it keeps its own single-sort test and declines data η on a multi-sort block, building the witness from that test.

The fast expression denotation, coherence, instantiation and WHNF proofs continue to use the same derived projection term (`Checker/Fast/{FExpr,Spec,Coherence,Instantiate,Whnf}.lean`). The independent large-elimination and recursor-permission tests still implement their original predicates.
#### 3. Domain and set models

In `Semantics/Soundness/Structure/Projection.lean` use `hs.recAllowed_field` and `hp.motive`/`hp.case` for all primary sorts to construct `RecTyping.structure_projection`.

In `Semantics/Soundness/Structure/Case.lean`, derive carrier relevance by contraposition from `hs.ordinaryLevel_inst_eq_zero_of_eq_zero`, and discharge sibling sorts `other ≠ s` in `structure_projection_recrArgs` from `structure_projection_type_properties`, `hsoundF.allMotiveTeleProperties`, `hsoundF.allCaseTeleProperties`, `hsoundF.allCaseTypeProperties`, and `RawFamily.ctxLam_openBeta`.

In `Semantics/Soundness/Rules/Inductive.lean`, `RawTyped.ctor`'s nonstructural branch uses `hs'.ctor_unique c` at sort `s` and `(hs'.no_recursive s c).elim f` for any direct recursive field `f` targeting a sibling sort `s'`, without `sort_unique`. Head classification remains stable under pullback.

The constructor/decoder algebra, recursor sections and observations quantify over the per-sort structural predicate (`Semantics/Basis/{Shape,Order,Coherence}.lean`, `Semantics/Domain/{Constructors,Inductive/Structure,Inductive/Decoder}.lean`, `Semantics/Interpretation/Recursor/{Section,Case}.lean`).

The structural constructor, projection-label, η and iota arguments consume the transported witness through `Semantics/{Syntax/Projection,Soundness/Rules/Inductive,Soundness/Recursor/Iota,Soundness/Structure/{Fields,Evaluation,Reconstruction,Eta},Soundness}.lean`.

In the set model (`SetSemantics/Environment/Inductive/Rules/EtaStruct.lean` and `SetSemantics/Soundness.lean`), `ctorResult_of_mem_sortValue` recovers `s₁ = s` from fibre membership via `sortKey_injective` (`SetSemantics/Consistency/Inductive.lean`) without `sort_unique`, `projTerm_denotes_field` fires `recGraph_iota_of_empty` (`SetSemantics/Inductive/Recursion.lean`) on `(s, c, args)` with empty recursive support without touching sibling sorts, and `etaStructRuleSound` closes both the zero-carrier squash branch and the positive-carrier reconstruction branch with no `LargeElim` or `sort_unique` hypothesis.

Once rule soundness is re-established the type-code read-offs for inversion, the unique-typing argument and typed subject reduction retain their statements and cases.
#### 4. Nested proof and specification

In `lab/ideas/kernel-soundness/nested-inductive-metatheory.md` update `IsStructure` (replacing `sort_unique` by block-wide `no_recursive`, keeping `no_nested` and `projectable`, and recording `T → T` sibling motives) in Definition 1.4 (§1.3), the §1.4 description of `etaStruct`, Specification B item 4, the (M9) audit row, and Lemma 3.13's `RawJudgment.etaStruct` bullet.

In the §3.1 reuse inventory record the revised projection-label premise and the two structural soundness edits above. The (M3) audit row still supplies the field motive’s recorded sort. The head-map case of Lemma 3.1 uses the updated `IsStructure.map`.

The `AllIsStructure` sections and observations (§3.5), the structural branch, and Lemma 3.13 refer to the per-sort structural witness, using field-specific permission and carrier relevance with the existing recursor interpretation while preserving the order of the induction.

In Corollary 2.10 and its §3.7 proof and the §4.2 structure η interaction, the witness belongs to the earlier public container; its ordinary projections are independent of how many IH slots a later view has. The recursor discipline in Definition 1.4, Lemma 1.5, relevance domination (M6), and the declaration-time elimination-mode discussion still concern elimination at the actual motive level.

Field projectability and block-wide non-recursiveness live within (M9), not as an extra well-formedness requirement on every inductive.

## Large elimination from nested propositions

Keep the Result A restriction `nnested = 0` on the singleton exception. In v4.36.0-rc2, zero genuinely nested Prop-result declarations get a primitive recursor with a free elimination universe. The temporary block starts with at least one public inductive.

Discovering a genuine nested occurrence appends at least one auxiliary. The ordinary generator sees at least two sorts. For a Prop result it takes the mutual-block branch of `elim_only_at_universe_zero` **before** testing empty/singleton constructors.

Restoration substitutes in the generated recursor type and copies its universe parameter list. Rust likewise generates on `nested.inds`, with `only_prop = true` for a zero result and multiple members, then restores. This argument concerns generated primitive recursors.

Individual predicates can also have derived eliminators. The non-nested singleton rule, including index-recoverable data, remains relevant. See Lean `src/kernel/inductive.cpp` (`elim_only_at_universe_zero`, `replace_if_nested`, `environment::add_inductive`), leap `kernel/src/inductive.rs` (`eliminates_only_into_prop`, `generate_nested`), metalean `Syntax/Inductive/LargeElimination.lean`, nested-inductive metatheory §1.3 and §4.1.

**Mathlib export census.** The `Mathlib` export including its imports in `term-elab/mathlib.ndjson` contains **7,013 inductive blocks**, **40** with a real nested view, and **13** of those 40 with one primary type and one constructor. All 40 have the extra elimination universe on every exported recursor.

Consequently zero of them have a possibly-Prop result and zero require large elimination from Prop. Count each top-level `inductive` record once, select records where any member of `types` has `numNested > 0`, count the subfamily with `len(types) = len(types[0].ctors) = 1`, and compare each recursor’s `levelParams` length with the primary declaration’s length plus one.

This measures declaration shapes. Projection and η *uses* require a separate count. The measured input is 6,258,342,501 bytes, SHA-256 `18448e5d228e385d75bf6bad5bd9208a8b561b5e395f372e85caa350211559c6`. Its header identifies lean4export 3.1.0, format 3.1.0, Lean 4.35.0. The source argument above uses the calculus page’s separate v4.36.0-rc2 reference.

At the boundary reproduce the declared motive-universe arity and prove `RecAllowed` at each use. A desire for a stronger induction principle would be a new calculus feature. An erasing domain model would need to recover a public constructor, its fields and IHs for each applicable view from indices or proof-irrelevant information.

The set model would need every allowed minor to give the same result on the erased proof and to satisfy dependent iota. The recursor typing, relevant-motive iota, K-like case and their subject reduction would need those witnesses.

Inversion and unique typing would depend on the repaired soundness. Translation alone cannot manufacture a data observation from an erased `PBox A : Prop` with constructor `A → PBox A`. There is no stock coverage gain for this extension at the pinned version.

## Other boundaries

### Lets and local definitions

Keep `.letE` and metalean's `Defeq.zeta`, whose premise types the *instantiated* body. Let `x := v : A` extend an evaluation substitution by v after checking A is a type and v has that type. Ordinary λ/Π extension lifts the substitution and adds a fresh variable. Reify the type returned for the body under this substitution.

For example `let A := Nat; (0 : A)` needs the local definition while checking the body. Abstracting A as a fresh arbitrary type loses the typing. Stock stores a local with value and can unfold it. Rust's checked let extends the environment with the evaluated value and its neutral let-local path can unfold a stored value.

Adding definition binders to core contexts would touch lookup, weakening, dependent substitution, semantic contexts/valuations and set environments throughout inversion, uniqueness and subject reduction. Prove the context-substitution invariant for both evaluators and reuse ζ. See Lean `src/kernel/type_checker.cpp`, leap `kernel/src/nbe.rs`, metalean `Syntax/Ctx.lean`, `Typing/Defs.lean`, `Metatheory/SubjectReduction.lean::WHRed.zeta_defeq`.
### Theorems, opaque constants and axioms

Check a theorem's proposition and its proof in the predecessor. Install it as metalean `.opaque t`, retaining the checked body's existence for `EntryWF.opaque`. Check an opaque data body's type likewise. Stock kernel `constant_info::has_value(false)` includes theorems and definitions, so stock δ can unfold a theorem.

It excludes opaque data bodies. Leap installs a theorem as `Kind::Opaque`, checks its body and proposition, and classifies it as opaque for evaluation. If stock unfolds a theorem p, the opaque constant and its translated proof are definitionally equal by `Defeq.proofIrrel` at the checked proposition, including under typed congruence.

That argument never identifies an opaque data constant with its body. A theorem-specific signature or reduction rule adds lookup, δ soundness in both models and a subject-reduction case without increasing the derivable equalities needed here. Keep ordinary axioms explicit.

Consistency for a particular prefix needs a set model of its axioms. Well-formed `axiom bad : False` alone cannot give it. See Lean `src/kernel/{declaration.h,type_checker.cpp,environment.cpp}`, leap `kernel/src/{declaration,check,parse,nbe}.rs`, metalean `Typing/Env/Defs.lean`, `Typing/Defs.lean::Defeq.proofIrrel`, `SetSemantics/Consistency/Main.lean`.
### Unsafe and partial declarations

State logical soundness for the safe dependency projection of a successfully checked environment. Enforce it transitively, including body, types, hidden literal/projection dependencies and authorized reductions. The executable checker may keep unchecked records in another part of the store. They are unavailable as logical constants, rewrite rules or witnesses for a later safe declaration.

Stock distinguishes safe, partial and unsafe reference modes. Rust installs uninterpreted unsafe/partial ordinary records after structural checks and prevents safe uses. A safe opaque wrapper with its own checked witness is judged on that logical body. Making unchecked recursion or arbitrary inhabitants into logical declaration rules would require a new soundness argument, and an arbitrary fixed point at `False` cannot satisfy the current consistency theorem.

Isolating records requires a lookup/prefix invariant in the twin and Rust but no core change. See Lean `src/kernel/{type_checker,environment}.cpp`, leap `kernel/src/{declaration,parse}.rs`, `kernel/src/builtins.rs::validate`, metalean `Checker/Slow/Loader.lean`, `Typing/Env/Defs.lean`.
### Universes

Map declared universe names bijectively to scoped parameters and interpret zero, successor, max and imax homomorphically. Prove every positive equality/order test for all natural valuations and commute with universe substitution. For example `imax u 0 = 0`, while `imax 0 1 = 1`.

Actual positivity, equality to zero and possible zero at some assignment have different consumers. Metalean already quotients levels by extensional equality. Stock compares normalized expressions. Rust uses a shared normalized comparison with case splits and finite representations.

The Verus postconditions of `less_or_equal` and `equivalent` (`kernel/src/verified_universe.rs`) quantify over every natural-number valuation on success. Relate their `read` to metalean’s `Level.eval`, the scoped parameter bijection and level substitution. The Lean twin and Rust refinement must respect the same bounds and failure cases.

Making the representation the core notion of equality would affect sort injectivity, unique sort, Π-formation, substitution and subject reduction, the domain relevance predicate and the set-model universe assignment. Retain the quotient and prove the executable comparison correct in the Lean refinement.

See Lean `src/kernel/level.cpp`, leap `kernel/src/{level_ast,universe,verified_level,verified_universe,verified_level_subst}.rs`, metalean `Level/Quot/{Basic,Order,Relevance}.lean`, `Frontend/Translate.lean`.
### Function η and proof irrelevance

Retain both existing definitional equalities. To compare a λ with a neutral, recover a Π, align domains, weaken under a fresh variable and compare the bodies at their common codomain. For `lamDF`, transport the body judgment under the second convertible domain by a typed identity substitution between the two extended contexts.

Leap explicitly compares domains and result types. Stock constructs an η-expansion after finding a Π. To compare proofs, recover definitionally equal propositions and two typings at the common proposition. Neutral proofs need not normalize. The same obligations apply inside a cache hit. Removing η or proof irrelevance would lose source conversions and tools for partial-head wrappers and K-like reduction.

Strengthening either to untyped extensional comparison would break the premises of semantic equality, uniqueness and typed reduction. Both models already validate the stated rules. See Lean `src/kernel/type_checker.cpp`, leap `kernel/src/nbe.rs`, `kernel/src/check.rs::function_eta_checks_the_domain_even_when_results_are_proofs`, metalean `Typing/Defs.lean::Defeq.eta, Defeq.proofIrrel`, `Semantics/Soundness/Rules/{Function,Core}.lean`.
### K-like reduction

Keep the derived `WHRed.klike_defeq`. The stock and Rust generators mark a single-sort, single-constructor Prop with zero fields, such as Eq. At a recursor application Rust reconstructs the nullary constructor applied to the major type’s parameters and compares its type to the actual indexed family.

Given the checked major, recursor, common Prop family and a constructor at exactly those indices, proof irrelevance equates major and constructor. Lift that equality through `Frame.recr.plug_defeq` and apply typed iota. A mismatch leaves the shortcut unavailable.

At an auxiliary component of the logical theorem use auxiliary iota. A primitive K-like rule would duplicate this derivation and add a constructor-recovery case in preservation and both models. Keep the executable type check even on neutral proofs. See Lean `src/kernel/inductive.h`, leap `kernel/src/{inductive,nbe}.rs`, metalean `Metatheory/SubjectReduction.lean::WHRed.klike_defeq`, nested-inductive metatheory Theorem 2.9.
### Quotient computation

Keep the four saturated operations and their wrappers. Stock and Rust reduce both lift and induction at `Quot.mk`, then reapply trailing arguments. Relate owner, levels, relation, major, minor and residual spine. Metalean has a primitive lift equation.

For `Quot.ind`, type both results at the motive applied to the constructor and use proof irrelevance, as in `WHRed.quotIndIota_defeq`. Treating all four constants as opaque axioms would lose lift computation. An added primitive induction equation would duplicate a theorem.

The existing domain and set interpretations supply the rules. See Lean `src/kernel/quot.h`, leap `kernel/src/nbe.rs`, metalean `Syntax/{Eq,Quot}.lean`, `Typing/Quot.lean`, `Metatheory/SubjectReduction.lean::WHRed.quotIota_defeq, WHRed.quotIndIota_defeq`, `Semantics/Soundness/Rules/Quotient.lean`, `SetSemantics/Environment/Quotient.lean`.
### Quotient installation

Stock inserts the package atomically. Rust accepts separate type, constructor, lift and induction records. The two eliminators both require the constructor and may arrive in either order. For one-way soundness of every checked prefix, install one bundled metalean `Entry.quot η` at the first verified source `Quot`, obtaining the exact witness `(E.get η).block = Eq.block` in its predecessor.

Expose only verified source names in the partial map to target heads. A later checked quotient record adds its map entry, and unrelated intervening declarations use ordinary weakening. This handles a declaration using `Quot` before `Quot.ind` is installed.

The kernel-to-derivation proof must identify Eq and each component’s canonical signature, arity and dependency visibility. Rust’s reserved-name checks also verify the single-member Eq package and the Eq constructor’s owner and field count.

Splitting the logical entry would instead change signature lookup, formation, both environment models and their prefix lemmas. The partial map keeps that work at the boundary in both evaluators. See Lean `src/kernel/quot.cpp`, leap `kernel/src/{builtins,declaration,quotient}.rs`, metalean `Syntax/Env.lean`, `Typing/Env/Defs.lean`.
### Metadata and evaluation hints

Erase metadata wrappers with their typing/equality witness. Binder annotations and user binder names have no logical effect. Rust aliases `MData` to its inner expression on import. Preserve ordinary applications of `eagerReduce`. Recognizing that constant can also change evaluation strategy. Justify every successful shortcut used in conversion.

Reject dangling bound indices, free variables outside the tracked context, unbound level parameters and unsolved metavariables at installation. Adding decorations to the calculus would add commuting cases to syntax inductions and both soundness proofs without improving the derivation of a checked declaration. See Lean `src/kernel/type_checker.cpp`, `src/Lean/Expr.lean`, leap `kernel/src/{parse,ingest,nbe}.rs`.

## Verification scope

The implementation claims, direct uses of the old structural witness and source-level recursor-generation argument were checked against the pinned sources. The export counts, byte size, header and digest were checked on the measured file.

The general selector induction, its kernel simulation, the revised η soundness and the transfer from native authorization to the arithmetic derivations are paper obligations for the formalisation. The set-model result for nested blocks requires the separate consistency construction.

## Core syntax changes beyond the nested-inductive extension

### 1. Structure η eligibility is the sole additional core change

Alongside `no_nested : ι.nnested = 0` and declaration-level `IsStructure.projectable`, replace `sort_unique` by block-wide `no_recursive` (`∀ s' c', IsEmpty (Fin (ι.ctors s' c').nrecFields)`) and populate sibling-sort motives (`other ≠ s`) in `IsStructure.projection` by constant `T → T` with constant identity minors.

Implement decidability, head-map, field-specific elimination/relevance lemmas, and `sortKey_injective`/`recGraph_iota_of_empty` set-model soundness together, update the structural checker and use this witness in (M9). `Defeq.etaStruct` keeps its existing constructor, premises, and recursor-defined `rebuildTerm`.

This change adds no constructor to `Expr`, `Sig`, `Env`, `Defeq`, `Frame` or `WHRed`. The nested extension itself still widens the existing `.recr`, its frame, signatures and rule data for auxiliary views. The executable kernels retain primitive projections.
