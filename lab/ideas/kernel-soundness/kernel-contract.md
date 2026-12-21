# A derivation contract for the value-based kernel

## Goals

Goal 1, fast building and checking, and goal 5, the formal theory of Lean. A successful safe declaration check should yield a derivation for the declaration the user supplied. Keeping functions as closures, computing on numerals and sharing work across declarations should be compatible with that theorem.

## Sketch

Write the Lean checker with the same value constructors, suspended computations, binder opening, reductions and conversion strategy as the Rust checker. Give each successful operation a theorem about expressions in a well-formed prefix. Prove these theorems together for finite executions.

Give a cache entry the theorem of the operation that inserted it, including its premises. Use the set model once, on the resulting derivations. The Aeneas refinement relates two executions of this value algorithm. It adds the representation proof for term IDs, arenas, interners, hash tables, reclamation and export input.

## Builds on

The rules and theorems cited below use paths relative to `kernel/verification/metalean/Metalean/`. Leap paths refer to `kernel/src/`. The declaration certificate is Result A and Specification B in `lab/ideas/kernel-soundness/nested-inductive-metatheory.md`, with the `IsStructure.projectable` amendment in `lab/ideas/kernel-soundness/calculus-boundary.md`.

The layer and executable trust boundaries are in `kernel/verification/README.md`. Stock algorithm references use `leanprover/lean4` at `v4.36.0-rc2`, especially `src/kernel/type_checker.cpp::infer_lambda, infer_app, infer_let, is_def_eq_binding, try_eta_expansion_core, is_def_eq_proof_irrel`. Stock acceptance is a coverage comparison. Derivability in the specified calculus is the soundness target.

## Open questions

- Can the compacted evaluation and inference keys be justified for dependent open terms without losing cache hits? First prove the hit lemma for a closure capturing `x : A` with the slot of `A` absent from the closure's free-variable mask, opened at two depths and with two universe substitutions. Measure misses for full-environment versus support keys on the same slice.
- Which speculative conversion hits have a common-type witness at the point of use? First prove the same-head dependent-spine case with a skipped proof and a later dependent argument, and the structural probe inside an opened λ. Count the hits that would require replay with a stronger contract.
- Does the generator produce typed correspondence for every restored formation field through dependent field exchange, including when the container itself uses nesting? At a zero result level, can unrestricted safe temporary-block acceptance also supply the public formation evidence needed for induction after proof erasure?
- Can the derived selectors, literal packages, native operations and import boundaries all meet the same translation theorem? First check a dependent second selector, a UTF-8 String observed by a projection, a relocated numeric definition, and a checked declaration that follows a failed or pending import. Benchmark the resulting checker before attributing a speedup to a deleted check.

## What success means

Fix a well-formed logical prefix E, an ordered telescope of universe names, a well-formed target context Γ, and a map from visible safe source names to installed entries or derived expressions in E. The map includes the identity of implicit dependencies such as the Nat constructors of a numeral. A source closure is interpreted after the active universe substitution θ and a simultaneous substitution σ for its source telescope into Γ.

Write `e*` for that instance of a translation of e. Translation can use the type and the environment, for example to select a recursor for a projection. A successful public check must supply scope, representation and translation witnesses for the *original* source. An internal theorem quantified over already denotable inputs is applicable only after the caller has discharged denotability, including implicit package dependencies.

Where there are several derivations of translation, require their typed results to be definitionally equal when a caller changes witnesses. Metalean's analogous quantification and coherence are in `Checker/Fast/Spec.lean` and `Checker/Fast/Coherence.lean::FExpr.Denotes.coherent, FExpr.Denotes.defeq`.

A definitional equality below includes typing of both endpoints. In a well-formed E and Γ the baseline inversion theorems are `Metatheory/Injectivity.lean::TypeEq.sort_inj, TypeEq.forallE_inj, Defeq.ind_inj, TypeEq.quot_inj`, uniqueness is `Metatheory/Unique.lean::Defeq.uniqTy, TypeEq.sort_uniq`, and typed weak-head reduction is `Metatheory/SubjectReduction.lean::WHRed.defeq, WHRedS.defeq, WHRed.klike_defeq`.

Result A supplies the corresponding nested theorems in its certified environment. Write `A ≃ B` for metalean's `TypeEq`, a chain of equalities at sorts.

Each subsection below gives a **Successful operation** followed by its **Obligation in E and Γ**:

### Full inference of source e, returning type value t

Given scoped denotable input and the certified context/substitution, exhibit a translation e* and a type T represented by t with `e* : T`. Full checking against a known type A additionally yields `e* : A`. If A is supplied as raw input, certify first that it is a type. A public “theorem” must have type in Prop. See `Checker/Fast/Spec.lean::InferSpec, CheckSpec, TypedSpec, CheckSpec.ofInfer`.

### Infer-only of e, or of a represented value v

For every supplied typing `e* : U` of that input, return a representative T with `e* : T`, hence `T ≃ U` by `Defeq.uniqTy`. For a value, the premise concerns its represented expression in this world. This is a conditional theorem, even if the same type is returned on raw untypable inputs. Full inference implies it using translation coherence. See `Checker/Fast/Spec.lean::InferOnlySpec, InferSpec.toOnly, InferOnlySpec.app, InferOnlySpec.letE`.

### Evaluate, apply a closure, step, or ask for WHNF

Given a typing `s : A` of the translated input to that operation, the returned v represents some `r` with `s ≡ r : A`. For application the input is the translated application, with the argument at the exposed domain.

For a projection it is the derived selector applied to the major. For an accepted sort or Π exposure, r has that shape, with its level or its two well-formed components. `RedSpec, SortSpec, ForallSpec` in `Checker/Fast/Spec.lean` distinguish equality from shape. A stuck observation may simply return the input.

### Convert terms at A

Given `s : A` and `t : A` in the same Γ, true yields `s ≡ t : A`. Witnesses that the types convert suffice by transporting one typing first. Neither witness can be obtained by assuming the success being justified.

### Convert types

Given `A : Sort u` and `B : Sort v`, true yields `A ≃ B`. This is TypeEqSpec, used on actual and expected types at a fresh application argument and at a declaration signature. The equality of u and v is a consequence of success by `TypeEq.sort_uniq`, `Defeq.uniqTy` and `TypeEq.sort_inj`. Equal levels alone do not establish equality of the types.

### Compare separately typed terms, where required

A stronger true result takes `s : A` and `t : B` and yields `s ≡ t : A`. It also gives `A ≃ B` by uniqueness on **t**, using the right endpoint. This is metalean's `DefEqSpec` in `Checker/Fast/Spec.lean`. Its `DefEqAtSpec` goes further and verifies typings itself. Keep the distinctions on a cache hit.

### Read back v

At a live scope and depth with a typed representation `r : A`, successful readback q is in scope and has a translation q* with `q* ≡ r : A`. Readback of a type satisfies this at its sort. Any successful second readback after weakening represents the weakened expression. Diagnostic printing of arbitrary data carries no inference authority.

### Admit a declaration

From the checked visible predecessor construct its specified logical extension and `EnvWF`, together with the source-name mapping and evidence for the submitted type and body. A duplicate or additional component may extend only the visibility map if it is identified with the same entry. Keep a witness for the actual declaration being checked, even when a worker sees a larger snapshot.

An implementation of type conversion can use the stronger comparison directly, as `Checker/Fast/Infer.lean::checkTypeEq` does. It can also use a homogeneous branch once it has established a common sort for the two types. If the sort witnesses have to be computed, infer their levels and compare the levels.

A failed comparison may decline. For a strong λ comparison without a common Π, compare the domains and recurse with the **strong** specification on the separately typed bodies under the left domain. The recursive success supplies the missing common body typing. This is exactly the argument of `Checker/Fast/Infer.lean::isDefEqLamTele`.

A strong proof-irrelevance leaf still needs equality of the propositions. Thus there is a sound design with no recursive full body-type inference on that path either. The cheaper homogeneous proof-irrelevance leaf can only be called or cached with its premise. Rust's `conv_types` handles “two types (or two terms of a common type)” with the same code in `kernel/src/nbe.rs`.

For example, actual/expected in `check_argument` are types, whereas the corresponding indices in `same_family_instance` can be terms.

In full application inference expose the function type as `Π x : D, C`, check the original argument against D and instantiate C. In infer-only, `Defeq.app_inv` supplies some `D', C'` and the argument typing for the already typed application. Unique typing of the function and Π inversion identify `D', C'` with the exposed components, and substitution transports the codomain.

This is the derivation that licenses `spine_type(check=false)`. Full lambda inference checks its annotation is a type and the body at a **fresh generic variable**. Formation of the lambda needs that generic derivation even when one actual application has already succeeded. In a let, metalean's `Defeq.zeta` requires the annotation's formation, the value at that annotation and the body *instantiated* with that value at a well-formed result type.

This permits checking the body in the extended value environment. All three source obligations survive even when evaluation discards the let. See `Typing/Defs.lean`, `Typing/Inversion.lean::Defeq.app_inv, Defeq.letE_inv, Defeq.lam_inv`, `Checker/Fast/Spec.lean`, `kernel/src/nbe.rs`.

## What a stored value represents

A demand world W fixes E, the permitted rule set at this declaration stage, the visible translation map, Γ, the universe interpretation, the local telescope including let definitions, and the live store generation. An origin gives the syntax or suspended operation, its capture, and the interpretation of each name and slot it reads.

Give a value a **representation judgment** `Rep(W,v,r)` for a particular core expression r. Its introduction records the following shape clauses. A typed handle for a source s at A adds `s ≡ r : A`; in particular r itself has type A. More than one origin may produce the same value. For identity shortcuts prove *coherence*: in the same demand world two typed representatives of the same value are definitionally equal at the first type.

Build this into the specification by fixing decoded syntax when possible and proving coherence for the relational cases (notably elaborated selectors and inferred codomains). Do not define representation merely as existence of some equal source of arbitrary shape. The application and head-observation proofs need the indicated binder, constructor or spine and its parameters.

- A complete environment denotes a substitution from its source telescope Δ into Γ: for each position i, `σ i : (Δ.get i)[σ]` after level substitution. A let local additionally denotes its declared value, weakened/substituted at its use, so unfolding it has a typed witness.

  A fresh rigid variable denotes the corresponding variable of the extended Γ. A persistent local denotes its particular local declaration or let interpretation. Use the weakening and lifting operations when passing under a binder. This description applies to arbitrary open terms and arbitrary future well-typed extensions, including contexts with uninhabited domains.
- A pruned environment retains a universe root and the images of the slots demanded by an operation. Its meaning is **relative to a caller's full typed substitution** agreeing on those slots. State the hit theorem universally over such callers; a hole (`Unused`) has no expression, type or readback.

  Missing images need not have closed inhabitants. For the same syntax, agreeing substitutions give identical raw instantiations when they agree syntactically on the free positions (induction through the syntax, shifting the support under binders). For typed but merely convertible images use typed substitution congruence on an appropriate dependent telescope.

  Inference also depends on a variable's type, including dependencies absent from the term's own mask. For `A : Type, x : A ⊢ x`, retain the typed origin of x and transport its annotation, or retain its dependency-closed context. Follow the stored type of a rigid and both the type and the definition of a local transitively.

  A retained x can thus carry a reference to A even if the captured frame has no physical slot for A. This reachability observation alone gives neither a well-formed smaller telescope nor transport of a derivation into it. Never infer “the typing derivation mentions only the mask” from the syntax lemma. Implicit dependencies introduced by translation, such as a projected field type or literal bindings, belong to this obligation too.
- `Lam(d,ρ,b)` and `Pi(d,ρ,b)` represent the translated binder on the captured domain and the body under the **lifted** substitution. Opening uses the fresh variable at the new depth, closing uses weakening and abstraction. Given a typed lambda, every typed argument a in every admissible weakened world makes the extended-capture body a representative of the application by typed β and substitution.

  For a Π its body represents the instantiated codomain. `LamType(d,ρ,b)` can be allocated by infer-only on raw syntax. Validating the Π produced by such a suspension proves formation of that Π. Full inference of its originating lambda still requires the generic body typing.

  For a typed lambda its suspension represents a Π with domain d and a codomain B obtained from a typing of b under a fresh variable. On a particular typed a the suspended infer-only call on b must return a type convertible to B[a]. Substitution gives one typing at B[a], infer-only gives the other, uniqueness identifies them.

  At another choice of generic B, use uniqueness under the binder. The fresh opening is a proof obligation even if no executable call quotes the lambda type. A masked-out formal argument in this suspension requires the support lemma for **inference**. If unavailable, give this suspension the actual argument. See `kernel/src/nbe.rs`.
- A neutral records a head and an ordered spine. A bound head is resolved at its binder level and its type is the weakened context lookup. A persistent local head uses its declaration index in a particular local context, independent of the fresh-binder depth. A constant head resolves to the exact installed operation at its instantiated levels.

  Use the typed partial-head λ wrapper until saturation. Nat and String represent their certified expansions; a stuck string-projection head denotes the same string expansion. Each app link supplies an exposed Π, an argument at the domain, and an updated result type after substitution; each projection link supplies the matching owner, legal selector and its dependent result at this *prefix* of the spine.

  Residual applications/projections after iota act on its typed result. A projection prefix cannot be replayed as a list of arguments. Raw spines can be built before any typing is known. A typed handle supplies the spine derivation via source inversion and the translation equations. See `kernel/src/nbe.rs` and the partial-application and projection sections of `lab/ideas/kernel-soundness/calculus-boundary.md`.
- Quoting a binder quotes its domain at the old depth, opens the body with that one fresh rigid and quotes at the incremented depth. Quoting a bound head uses `depth - 1 - level` after checking the level is in scope. A local index must belong to this local context.

  Quote applications in spine order. Prove by induction on the successful quote, using coherent generic opening at a binder, congruence for the quoted children, and the selector translation for projections. Noncanonical representatives are allowed. Ordinary reduction, native computation, structure η, K-like substitution and quote are different operations, each with its own justification. See `kernel/src/nbe.rs`.

The fundamental invariant is a conditional statement about the **same run**. Starting with related concrete and logical stores, every finite successful evaluation of an origin whose source has a typing extends the store invariant and returns the typed handle above. Entries filled by unchecked evaluation have the universally conditional reduction/representation specification; their insertion cannot certify an untyped origin.

Prove the operation clauses by mutual induction on finite execution derivations (or on supplied fuel for that execution). A hit consumes an earlier store theorem, recursion uses a strictly smaller subexecution, and a loop composes the proofs of the iterations that ran.

Carry the valid-entry invariant also through caught errors: retain only completed entries satisfying their specs, or roll back. No circular assumption that `checked_type` is correct because `conv` said true in the very same pending call. This is an implementation proof to produce, not a consequence of syntactic subject reduction alone.

For example `(fun x : Nat => Nat.zero) True.intro` may evaluate to zero. Successful checking of zero cannot license the submitted application. In the other direction, if the submitted major of a recursor checks at `I ps is` and evaluating it gives constructor κ, the handle supplies `major ≡ κ : I ps is`.

Taking the right endpoint gives the precise fact needed by iota, including for proofs. A set model in which all proofs have the same denotation cannot recover it. In particular a lambda at `Bool → True` cannot be copied into a `Nat → True` argument slot on the strength of its set meaning.

A stale String wrapper, a copied oversaturated spine or a Π exposed on only one trace cannot be justified by comparing two raw runs. The proof uses the actual argument telescope, actual declaration bindings and a composable equality for each executed step. These address the obstacles to a trace-only proof (notably domain alignment, retyping, and quotient slots). The proved syntactic `Defeq.retype` has an equality and a typing of the same left endpoint as premises.

## Cache contract

A key is adequate when equal keys imply the entry theorem is applicable at the hit. The logical key includes dependencies of the judgment, some of which can be implicit in store ownership or eliminated by a transport proof.

A source-level term ID is stable only in its immutable arena lineage. A typed result can move from a checked predecessor to a larger visible prefix by `Defeq.map`; moving to a sibling or an earlier prefix needs an independently established common origin or a dependency-local theorem.

An ordinary environment extension preserves existing logical declarations. Publishing a recursor, replacing a provisional axiom with a constructor, changing a level-name mapping, or rewinding a scratch arena is not such a weakening. A failed lookup becoming successful can also change an *operational* answer.

Each subsection below names the **Store data and physical key** followed by its **Invariant and admissible hits**:

### `u, imported, lists/list_ids, const_lists, level_eqs, substs/subst_ids, subst_levels, subst_lists`

Import by frozen input level identity; lists by ordered elements; constant-term lists by frozen expression; level verdict by ordered pair in this interner. Equality means equal evaluations at **all** level assignments, including zeros under imax.

A substitution root key is (declaration name, actual level list) with its immutable ordered formal list; identity roots represent the identity assignment. Substitution-cache keys are (substitution ID, level/list). Match arity and parameter scope at checked use. Distinct universe-name orders are different substitutions. See `kernel/src/nbe.rs`.

### `vals, spines, heads, apps, proj_apps, vars, locals/local_ids, sorts, nats/nat_ids, literals`

These intern representations, not typings. Constant key (name, levels) presupposes the same installed class and owner; undeclared atoms are deliberately not entered in `heads`. App key (function, argument); projection key (major, owner, field); retain order, projection tags and live identity.

Numerals key by integer, sorts by level, literals by frozen literal node. Rigid key (binder level, type value) can denote the corresponding variable separately in many contexts; a pair hit uses *one coherent assignment* of all rigids to the demand context.

Two same-depth fresh variables independently embedded as different variables in a larger context do not become equal. Local key (local-context ID, index, annotation, optional definition) requires an immutable local prefix, including dependencies of its annotation/definition. `Checker::continuing` must restore precisely that prefix. See `kernel/src/nbe.rs`, `kernel/src/check.rs`.

### `envs, extended, frame_values/frame_ids, pruned/pruned_before, exact_vars, sparse_envs, sparse_keys, complete_envs`

Intern single bindings by (parent, value), dense masked frames by (universe substitution, mask, ordered retained values), sparse representatives by (substitution, ordered index/value pairs). Validate actual keys on hash collision. Pruning hints need matching presence and parent semantics; exact supports key by immutable expression, sparse-key hints by environment and expression, completeness by live environment.

Completeness here means presence of slots, not typing. Preserve index offsets across 64-bit frame boundaries. Require the full-substitution agreement lemma specified above, including types where inference demands them. See `kernel/src/nbe.rs`, `kernel/src/nbe/env_index.rs::EnvIndex::probe`.

### `eval, consts, local_eval, local_values`

(Support environment, expression) gives the conditional evaluation theorem; (universe substitution, frozen const/sort expression) gives the instantiated observation. Engine-local evaluations use (universe root, term) with no loose binders and one append-only local context. A local-value hit by index has the local-declaration witness. Closed value graphs and closed syntax can still depend on named declarations. See `kernel/src/nbe.rs`.

### `const_types, unfolded, rules, known, native, signatures, string_expansion_supported`

Record the type and transparent definition or authorized equation of the resolved declaration at (name, levels); for a rule include recursor, actual rule RHS and instantiation and establish its public constructor/view. Known names and String schema are per environment.

Name-only native authorizations include the immutable transitive reference package and signature/relevance masks include the exact defining type/body. A proof bit must be uniform at all advertised instantiations and earlier argument substitutions. An absent bit needs a proof by unfolding and binder congruence for the application *at this arity*, including the dependent type and remaining binders.

A default relevance signature after failure does not disable the separately computed `absent_arguments` mask. Each set bit needs its own theorem. Generic origins for these tables may be weakened; name coincidence across snapshots is insufficient. See `kernel/src/nbe.rs`, `kernel/src/native.rs`.

### `scopes, const_infer, infer, local_infer, types, checked, props, string_types`

Scope IDs record (ordered level names, unsafe, partial), alongside the implicit prefix and local-context discipline. `const_infer` uses (universe substitution, const expression) with a last-checked scope. `infer` uses (compacted environment, term) with a mode/scope stamp, `local_infer` (root, term) for full inference in one local context.

`types[v]` is conditional infer-only; `checked[(v,scope)]` certifies the represented value. Neither credits full source inference for another origin. `props[whnf(type)]` on true certifies membership in sort zero given a type; `string_types[(literal,scope)]` certifies its expansion.

Only a full result can serve a full request. Preserve the distinction between the infer-only stamp zero and a positive check-scope stamp, including when updating an existing entry. `ANY_SCOPE` needs safe, closed, monomorphic, local-free input and invariant declaration visibility, including expansion dependencies, plus weakening into the demand prefix. See `kernel/src/nbe.rs`.

### `Slot.whnf_or_domain, Slot.red, closed`

The slot kind chooses cached neutral WHNF versus captured binder domain; a successful reduct carries conditional typed equality, a cached domain denotes the actual annotation. A `STUCK` mark is a strategy observation in its snapshot, with distinct `NONE` for untried.

The lazy open-numeric delta alternative is intentionally not stored as the common reduct. `closed[v]` describes the implemented variable scan of an immutable graph for strategy selection, not absence of all context/constant dependencies or a source typing. See `kernel/src/nbe.rs`.

### `equal, unequal, incongruent`

Each uses the ordered value pair and lazy/eager partition. Every unqualified positive entry carries strong DefEqSpec at each compatible demand world, including under reversal of the canonical pair by symmetry and retyping. A common-type-only success is consumed locally and may be published only with an independent strong proof.

Eager and lazy positives can express the same predicate while differing in search order, cache effects and bounded success. For each `Step::Next`, prove that a typed success on the successor implies a typed success on the predecessor and transports the premises forward.

For `succ a` versus a nonzero numeral, lifting uses successor congruence and the numeral equation, not equality of a pair with its predecessors. Cache a visited pair only with its own resulting theorem. A negative verdict or structural mismatch may prune search and lose completeness; neither supplies definitional inequality. Preserve strategy, fuel/abort policy and store effects as needed for operational refinement. See `kernel/src/nbe.rs`.

### Reduction trials, engine-local hints and store lifetime

`trial_evals` compares exact (environment, expression) on each window hit; a collision can forget work. `first_trial_env, admission, in_whnf, probe, aborted, eager` govern scheduling and budgets. Before rolling back, prove every retained key **and payload**, including local values, hints and red/WHNF slots, refers only to retained objects with unchanged meanings.

The checkpoint may reclaim a suffix when the result lies in the earlier prefix and no new local rows need retention. Commit completed trial entries with their insertion theorems. Flush generation-dependent entries on arena reuse.

`release_values` keeps name-based signatures and native verdicts, so their declaration bindings must outlive the reset. The ordinary quote creates terms in interface-local storage; it has no shared quote-result table. See `kernel/src/nbe.rs`, `kernel/src/nbe/reduction.rs`.

The cheap key can survive a missing physical context field **if** its soundness theorem is parametric in every interpretation allowed by that key. Until proved, use the checked prefix/local-context identity and unpruned environment for dependent requests; this adds key words and loses hits across different captures or sibling scopes.

For a closed entry, derive it at a common checked prefix once and weaken at each later hit. This preserves cross-declaration sharing along that lineage with an ancestry test. For pair verdicts, publish only a strong theorem. Establish prefix equality before a homogeneous subcomparison in a dependent spine.

Raw structural reflexivity and independently justified strong hits need no such test. These restrictions concern what a *hit can prove*; the presence of a compact key in Rust by itself establishes neither soundness nor a counterexample to the executable.

`congruent_step` compares eliminations from the end. `conv_spines` and `probe_spines` collect pairs and skip masked positions from the end but compare the retained pairs from the beginning. Deferral of a skipped-position proof until earlier domains have been aligned is sound if the final success discharges every deferred premise.

For a common-type-only recursive comparison, build its domain evidence from the *preceding* spine equalities first, even if the implementation short-circuits in another order. If that evidence cannot be recovered without circular cache use, compare left to right or use a purely structural/strong comparator throughout that probe.

`congruent_body` disables a top-level equality hit but `congruent_step` can call `congruent` on subarguments, which can read positives. Every such use needs the invariant.

A skipped proof slot is legal after earlier domains agree by dependent substitution and the signature proves the common domain is Prop. For proof slots use `Typing/ProofFields.lean`, `SubstEq.of_proof_or_eq`: given a well-formed telescope, two well-typed substitutions and for each slot either propositionality of the left-instantiated domain or typed equality of the images, induction on prefixes transports the right image before applying proof irrelevance.

This applies to the argument telescope up to the first projection. Subsequent eliminations use the typed result of their actual prefix. This justifies the logical step behind `Signature.argument_props` once the computed bit implies its universal premise.

A skipped absent slot can have **unequal** arguments; unfold the authorized definition through its lambda prefix, show the residual expression and dependent type are insensitive to the argument, then compare the residual applications. Ordinary head congruence would incorrectly require equality of the skipped arguments. Until this lemma covers partial application and subsequent projections, compare that slot or unfold.

Cost: one argument comparison per previously skipped unequal-ID slot or one definition unfold. No source measurement isolates this change. See `kernel/src/nbe.rs`.

## Disciplines of a kernel using the contract

1. **Source typing and captures.** Distinguish full checking of the submitted source, conditional infer-only, and checking a raw represented value. Put only typed images into a substitution advertised as checked. Preserve generic body typing through closure opening. At a boundary accepting arbitrary captures, validate the images used before granting checked status. An infer-only cache hit requires the typing of that same origin or representative.
2. **Typed reduction and readback.** Consume each reduct only with a typing of its source. Carry equality through the actual frame, including residual eliminations, in the same world and rule stage. Preserve the matched owner, rule, levels as instantiated, constructor layout and arity. Apply K-like replacement only with a same-instance witness. Separately justify every observation implemented by a derived equation.
3. **Conversion interfaces.** Distinguish conversion of two types, conversion of two terms already at one type, and strong conversion of separately typed terms. Strong recursive successes must align endpoint types as well as compare terms. In particular align lambda domains and compare proof propositions on this path. Establish the common type before invoking a homogeneous shortcut.
4. **Positive reuse.** Put only strong, world-valid theorems into the unqualified equality cache. Validate every producer, every visited-pair implication and each subargument probe. Transport dependent domains along preceding argument equalities before using homogeneous comparisons or skipping proofs. Treat an exhausted budget or a failed search as a control decision.
5. **Storage and transport.** A hit needs exact live identities and compatible captures, universe substitutions, local contexts, rules and declarations, or a proved transport for the differing keys. Treat speculative work transactionally. Preserve object generations and every retained dependency at rollback, release and reuse. Parameterize a compacted capture theorem over the caller’s full substitution.
### 6. Admission

Supply each job with its authorized predecessor dependencies, including implicit packages. Discharge them in order, isolate unsafe/partial dependencies, and keep family-only rule proofs separate from full-block proofs.

Install canonical operations with their declared types, minor and field order, IH binders and computation equations. For consistency, the nested generator must also certify typed correspondence in both directions between restored formation clauses and the specialized public constructors, including every field with no IH slot.
### 7. Feature and model witnesses

Justify derived selectors, structural eligibility (at every valuation a zero owner level forces every field level to zero), literal expansions, quotient package identity and native arithmetic at their actual use. For consistency, establish universe smallness, recovery for large elimination and a model of the admitted axioms.

Check positivity on the complete public constructor clauses at the actual term and universe parameters, including recursive binder domains, child and result indices, and dependencies through earlier fields. For a genuinely nested block whose result can be Prop, require a finite positive public presentation with child evidence for every advertised IH at every zero valuation.

Reject a declaration with an unsupported zero case, including a zero instantiation of `Sort u`. [Proof of the admission conditions](nested-inductive-consistency.md)

## Which checks can be removed?

The first table counts twelve candidate sites or groups of closely connected sites in the value algorithm. Eleven are removable **given their listed premises**, including seven of the first eight. One stays on the raw-validation path.

This counts conditional mathematical redundancies. Applying them in the executable requires discharging the implementation obligations in each row. Each row identifies the discipline that supplies its caller hypothesis and the open proof, if any, that the value machine enforces it.

“Proved given” refers to the stated implication. If the needed bridge is open, unconditional removal from that implementation is conjectural. Rust symbol names without a path refer to `kernel/src/nbe.rs`. Baseline metalean theorems are mechanized. Result A for nested blocks has a paper proof.

Each subsection below states the **Check and disposition**, followed by its **Exact premise at the call** and **Derivation, source of the premise and implementation status**:

### 1. `conv_lambdas` innermost body type inference/comparison. **Removed from Rust.**

- **Exact premise at the call:** Separately typed lambdas in one world, successful domain conversion and strong recursive comparison of their opened bodies. At an explicitly shared Π, a homogeneous recursive comparison suffices.
- **Derivation, source of the premise and implementation status:** **Proved and removed from `kernel/src/nbe.rs`.** `Defeq.lam_inv` types both bodies, `Defeq.snocConvTy` aligns the binder contexts, strong success types the right body at the left body type. Use `Defeq.lamDF` and retype the result. At a shared function type use `TypeEq.forallE_inj` to align the codomains. The strong route retains the domain comparison. Expression proof in `Checker/Fast/Infer.lean::isDefEqLamTele`. In the refinement proof, `CacheOK.equal` → `ConversionEvidence` → `derives_sound` → `conv_lam_core` proves the strong comparison on separately typed operands.

### 2. `conv_eta` body type operations. **Removed from Rust.**

- **Exact premise at the call:** Typed lambda and other term, infer-only and typed Π exposure for `value_type(other)`, aligned domains and a strong comparison of the opened lambda body with the fresh application of the weakened other term.
- **Derivation, source of the premise and implementation status:** **Proved and removed from `kernel/src/nbe.rs`.** `Defeq.appDF` types the fresh application, strong comparison supplies equality at the left body type, lambda congruence and `Defeq.eta` finish, with symmetry for the opposite orientation. Domain alignment can instead come from a supplied common Π. Expression proof in `Checker/Fast/Infer.lean::isDefEqCore` (`.lam` vs general term branch). In the refinement proof, `Derives.convEta` and `Derives.convEtaR` (`Layered/Nbe/Judgments.lean`) omit the body-type and type-conversion premises, and `sound_convEta`/`sound_convEtaR` (`Layered/Nbe/Sound/RescopedAndCheckRules.lean`) obtain the codomain equality from `Defeq.uniqTy` on the two typings of the applied neutral.

### 3. Second comparison of exposed Π types, `conv_exposed_pis`. **Removed from Rust.**

- **Exact premise at the call:** At each caller both domain codes are types and the preceding `conv` or `conv_types` has already proved their TypeEq.
- **Derivation, source of the premise and implementation status:** **Proved given** disciplines 2–3 (`TypeEq.forallE_inj` on typed exposures) and already removed from `kernel/src/nbe.rs`. The first argument-domain conversion and Π exposure for consuming a function remain.

### 4. Ban on an equality-cache hit at the root of an opened lambda body, `congruent_body`. **Removable.**

- **Exact premise at the call:** In the aligned fresh context each body is individually typed. Every admissible hit on the pair, at this scope and generation, implies strong DefEqSpec. The codomains need not yet have been aligned.
- **Derivation, source of the premise and implementation status:** **Proved given** disciplines 3–5 by applying the stored theorem to those two typings. Subargument calls of `congruent_step` already consult positives. The strong theorem for speculative insertions, dependency ordering and `Step::Next` promotion is open. The deliberately injected entry in the `kernel/src/nbe.rs` source test illustrates why merely allowing all current bits here supplies no proof.

### 5. Non-K iota major fitting. **Removable.**

- **Exact premise at the call:** The whole redex is typed. Its actual major is equal at the expected indexed family to the matched public constructor. Any preliminary numeral, String or structure-η expansion has this same typed equation. The selected rule, field layout and remaining spine are known.
- **Derivation, source of the premise and implementation status:** **Proved given** disciplines 2, 6–7. Frame congruence and the right endpoint type the observed constructor at the expected family. Compare its constructor-result typing by `Defeq.uniqTy` and `TypeEq.sort_uniq`. At the same public head and primary sort, `Defeq.ind_inj` identifies levels and gives each parameter/index equality at some type, which can be retyped against the telescope.

  This is the inversion used in `WHRed.iota_defeq`, including at zero level. Use Result A Theorem 2.7 for the auxiliary case. Drop the duplicate positive-branch family parameter comparison and the possibly-Prop actual-type/instance check.

  Retain the tag and arity match. The `string_major && !positive` coverage restriction needs its own String argument to relax. Public-rule correspondence, representation of the major and expansion bridges remain open.

### 6. Quotient major fitting, `quot`. **Removable.**

- **Exact premise at the call:** Typed actual lift or induction with saturated arguments, matching Quot package and a major observed as its constructor by equality at the expected quotient type.
- **Derivation, source of the premise and implementation status:** **Proved given** disciplines 2 and 7 by `WHRed.quotIota_defeq` or `WHRed.quotIndIota_defeq`, using `TypeEq.quot_inj`, and proof irrelevance where the motive requires it. Both fitting branches are redundant.

  Use `Typing/Inversion.lean::Defeq.quotLift_prem, Defeq.quotInd_prem, Defeq.quotMk_inv` on the translated redex. Preserve the correct representative slot, admission/application premises and trailing eliminations. Package installation and typed value-frame correspondence need their implementation proofs.

### 7. Possibly-Prop constructor recheck in `project`. **Removable at a legal selector.**

- **Exact premise at the call:** The *specific* selector applied to this typed major has a derivation, including universe/elimination permission and all earlier selectors used by its specialized dependent field type. The observation identifies its actual matching constructor.
- **Derivation, source of the premise and implementation status:** **Proved given** disciplines 2 and 7 by `Inductive.IsStructure.projTerm_hasType, projTerm_ctor_defeq, projTerm_congr_defeq` for the base structure case. Removal for additional owners requires the open derived-selector theorem and, on η paths, the widened projectability theorem. A raw projector that promises to check legality must keep that validation somewhere. A typed constructor in Prop alone supplies no permission to extract data; see the `kernel/src/nbe.rs` source tests.

### 8. Checked bound lookup `Node::Bound(i)` in full inference. **Still needed on unchecked captures.**

- **Exact premise at the call:** A typed image at the substituted declared type follows from lookup only in a certified substitution. The raw lambda and Π branches of `checked_type` re-enter full inference on their captured environment.
- **Derivation, source of the premise and implementation status:** **Global removal unjustified.** Discipline 1 permits infer-only lookup via the substitution typing, `CtxWF.varLast` for fresh variables, and `Defeq.uniqTy` for its returned type. It retains validation for raw captures. For example an unchecked evaluation of `(fun (x : Nat) => fun (_ : Nat) => x) (Nat.succ True.intro)` can capture the ill-typed neutral as the outer image.

  The inner bound lookup using `spine_type(false)` can return Nat solely from the head type. That cannot validate the represented closure. The example distinguishes the internal interfaces and asserts nothing about admission of a complete declaration stream.

### 9. Forced domain WHNF in `LamType` instantiation. **Removed from Rust.**

- **Exact premise at the call:** The argument fits the domain and there is a generic typing of the suspended body. Infer-only at the actual argument satisfies its conditional specification.
- **Derivation, source of the premise and implementation status:** **Proved given** disciplines 1–2 (`Defeq.substitution`, conditional infer-only and `Defeq.uniqTy`) and already removed from `kernel/src/nbe.rs`. The value-suspension proof for an omitted unused argument remains part of the pruned-environment obligation.

### 10. `structure_eta` rechecking a projecting major. **Removable.**

- **Exact premise at the call:** The major already has a typed mixed application/projection spine, with legal selectors at each prefix. The owner meets the structural criterion including `IsStructure.projectable`.
- **Derivation, source of the premise and implementation status:** **Proved given** disciplines 1–2 and 7. Infer-only of that exact major and uniqueness recover its type. Use selector congruence, typed rebuild, and `Defeq.etaStruct` at the common owner. The `nonrec_structure` and positive-instance/`And` paths need the identification with the calculus eligibility rule at every use.

  The base lemmas are in `Typing/Structure.lean` and `Metatheory/SubjectReduction.lean`. General selector and revised η proofs, also needed at `conv_structure_eta`, are open.

### 11. Round-trip WHNF rechecking in `Checker::certify` (`kernel/src/check.rs`) and positivity (`kernel/src/inductive.rs`). **Removable.**

- **Exact premise at the call:** The original submitted type has been checked at its sort. The *actual* reduction and readback give equalities there using only rules allowed at that declaration stage.
- **Derivation, source of the premise and implementation status:** **Proved given** disciplines 1–2 and 6. Compose `WHRedS.defeq` (or the typed derived equations) with readback. The right endpoint supplies reduct typing and transitivity gives the round-trip conversion. Keep source formation and identification with a positive presentation admitted by the model. Typed readback and family-only reduction/regularity in the value checker are open.

### 12. Generated recursor/rule retyping (`kernel/src/inductive.rs`). **Removable.**

- **Exact premise at the call:** This installer produces the canonical recursor type and canonical rule RHSs for this certified block, with the exact public views, substitutions, field permutations and IH binders, or proves typed equality to them.
- **Derivation, source of the premise and implementation status:** **Proved given** discipline 6 by nested Lemma 3.3(2–3). The correspondence of the generator and exported rules to those objects is open. Keep original constructor and family-only specialization witnesses. A RHS having an independently checked type does not identify the equation it computes.

The remaining decisions apply both to the twelve sites and to other callers. A local consequence assuming a stronger caller premise does not count as another globally removable check.

Each subsection below names a **Check or guard** followed by the **Decision and reason**:

### Proof irrelevance

**Still needed in strong conversion.** For `p : P, q : Q`, prove P and Q convertible and P propositional. In homogeneous comparison already at P : Prop the repeat type lookup/conversion is **removable given** that premise by `Defeq.proofIrrel` and uniqueness. A homogeneous success goes only to that caller.

### K-like candidate

**Still needed.** `WHRed.klike_defeq` needs the proof and the candidate constructor at the same indexed proposition. Knowing `p : Eq α x y` does not type `Eq.refl α x` there without index alignment. Use proof irrelevance and typed iota after that alignment.

### Structure and unit-like η

**Still needed.** Establish the eligible non-indexed structural owner at its primary sort, lack of recursive/nested fields, head-wide projectability, and common owner type. A one-constructor family alone supplies no η rule. At zero fields rebuild both endpoints. At a common structure type only the repeat endpoint-type alignment is **removable given** that type by uniqueness and `Defeq.etaStruct`.

### Full application, annotation, retained or skipped source arguments

**Still needed on fresh source.** `Defeq.app_inv` yields argument fitting for an *already typed application*. In that case repeat domain checking by infer-only is **removable given** its premise by Π inversion, substitution and uniqueness. An unused source argument still needs its initial check. Absent/proof signature bits require separate lemmas, including at partial arity.

### Structural probes, pair caching, bounded conversion

**Still needed for positive use.** Supply typed congruence/coherence, equality for each authorized unfold, and the theorem justifying every hit. Budgets and choice of eager or lazy delta are search policies. Failures can steer search but never certify a positive mathematical claim of inequality.

### Native operations, binary numerals, strings and predecessor comparisons (`kernel/src/nbe.rs`, `kernel/src/native.rs`, `kernel/src/builtins.rs`, `kernel/src/nbe/string_schema.rs`)

**Still needed.** Prove exact reference-package resolution, safe dependencies, operation equations, integer and bound correctness. A typed numeral/successor equation licenses lifting a predecessor comparison.

Per-occurrence String checking is **removable given** a schema theorem for the actual installed package and expansion; that bridge is open. The 32-bit count and 128 MiB result caps on power and left shift are resource policy. Preserve successful-result correctness and safe bounds arithmetic.

### Safety, scoping, visibility, universe and declaration checks

**Still needed at admission.** The kernel accepts unsafe inductive blocks and tests that safe code cannot refer to an unsafe negative block (`kernel/src/inductive.rs`). Keep every dependency of safe typing, reduction, native computation and cache reuse within the translated safe fragment. Preserve universe arity, scope and all-valuation checks including imax.

### Nested certification, positivity, large elimination, smallness and axioms

**Still needed where specified by the claimed result.** Derivability needs a certificate for the specified rules. Consistency additionally needs the set-model conditions below. Exact container result-level equality and index-level descriptors have no removal theorem for a concrete generator or set model merely because Result A omits them.

## Declaration admission and consistency

Proceed in dependency order on successful input. Validate universe and term scoping, fresh binding/identical redeclaration, declared arity and visibility, including literals, local definitions, safe/total flags and implicit operations. For a safe axiom, check its type in the predecessor. For a definition, check its closed signature and check the submitted body there against it.

For a theorem additionally require its statement in Prop and keep its proof opaque. An opaque constant needs a body typing witness even though its logical entry forgets the body. Construct `EntryWF` and use `EnvWF.snoc`. For an inductive enforce the syntactic certificate and identify all translated heads, recursor types and equations; introduce the block together.

For Quot, identify the installed Eq package and its exact block, create the bundled logical entry at the verified source Quot declaration, then expose the remaining source names as their records are verified. See `Typing/Env/Defs.lean`, `Typing/Env.lean::EnvWF.entryWF, EnvWF.eqBlock`, `Checker/Fast/Check.lean::checkAxiom, checkDef, checkTheorem, checkOpaque, checkQuot, checkInductiveEntry`, `kernel/src/check.rs`, `kernel/src/quotient.rs`.

In a batch, a source lookup may physically succeed before the predecessor's proof is available. State the per-job theorem universally over well-formed interpretations of **its own authorized dependencies**, then discharge them in declaration order after all jobs succeed. Show that lookups, positive cache entries and implicit packages actually used at that job have such predecessor witnesses.

Re-check an entry at the intended predecessor if a shared snapshot cannot supply this. Merely taking a derivation in a finally well-formed larger snapshot would assume the result of the induction. On an individual API with provisional installations, distinguish checked results from pending entries and invalidate their dependent permissions after a failed transaction.

An imported trusted basis needs its own well-formed translation and, for an absolute consistency conclusion, a model. See `kernel/src/declaration.rs`, `kernel/src/parse.rs::Input::check_dependencies, Input::flush, check_run, check_jobs, check_job`, `kernel/src/parse/{transaction,trusted}.rs`. The Aeneas theorem must cover the actual success boundary, including draining all jobs and identifying input syntax in frozen storage.

For nested admission the sufficient certificate supplies predecessor parameters, indices and ordinary fields with their recorded levels, recursive binder telescopes, self-free family-only recursive return indices, typed constructor result indices, earlier public container heads and actual parameter substitutions, well-formed specialized IH telescopes and target conversions over the extended environment.

Check relevance domination at each auxiliary view with a public constructor and the legal elimination level at each recursor application. Keep installed predecessor witnesses and the revised structure/large-elimination disciplines. Run designated template typing and conversion at an intermediate interface which exposes the new formers and all earlier rules.

Prove that successes there give family-only derivations, including their conversion premises and the restricted regularity condition for quotient rules. The rule set in force is also a dependency of typed cache hits: a full-rule derivation from the same store can be reused here only with evidence that every head rule it uses is allowed.

One can partition positive entries by this intermediate interface. The lost hits are precisely those without a transport witness across the stage boundary. Ordinary full conversion or prefix scoping alone does not yield those derivations.

Exact equality of container result universes, index-level descriptors and a separate check of generated rule typing do not occur as premises of Result A. The first two may help prove a concrete generator correct or establish smallness; do not delete them from a consistency-enforcing validator on the strength of Result A. See `lab/ideas/kernel-soundness/nested-inductive-metatheory.md` §2.2, Lemma 3.3 and the (M1)–(M10) audit, `lab/ideas/kernel-soundness/calculus-boundary.md` under structure η, `kernel/src/inductive.rs`.

For consistency the model must interpret every admissible data family in its declared universe and validate every allowed computation. Specialize the earlier container at its actual parameters before certifying positivity. For each correctly sorted candidate primary family, show that each restored clause and its public constructor admit exactly the same ordered field tuples and compute the same result index and public value.

Lift the typed family-only conversions through the field exchange and each recursive binder. Check independence of binder domains and keys from the candidate family, including dependencies through earlier field values. This obligation covers every formation field, even one that was ordinary for the earlier container and has no IH.

Establish bounded supports/smallness of the ordinary fields, the branching domains of recursive functions, and the specialized container operations at **every** universe valuation. The certified clauses generate a simultaneous well-founded family whose fibres lie in their declared universes and whose eliminators compute at each advertised slot.

At a positive homogeneous result level the restored correspondence gives leastness of the public auxiliary fibres by rank induction. At level zero proof erasure loses that rank. For any nested declaration admitting a zero valuation, verify the finite positive public presentation and match each advertised IH to child membership evidence at that valuation. Reject the declaration if any such case lacks support, including `u = 0` for a result in `Sort u`. [Construction and kernel implications](nested-inductive-consistency.md#from-temporary-block-checks-to-public-clauses)

In Prop use the squashed interpretation and justify any permitted large elimination by the stipulated subsingleton/recovery argument; prove the structural projections/η at the stated projectability levels. Retain the Eq and quotient interpretations and the model evidence for permitted axioms.

The base construction uses `Typing/Defs.lean::InductiveWF`, `SetSemantics/Environment/Inductive/Model.lean::InductiveWF.model`, `SetSemantics/Inductive/Universe.lean::CtorCode.DomsIn, CtorCode.support_card_lt`, `SetSemantics/Consistency/Extension.lean::Env.Model.extend`, and the inaccessible-cardinal assumption.

`SetSemantics/Consistency/Main.lean::consistency` proves `Env.Con` over the classical base with an axiom-free extension. A custom safe axiom may be well-typed while asserting False. For unrestricted custom axioms the model conclusion is relative to interpretations of them. Identifying a source declaration named False with the intended empty proposition is likewise a translation/model obligation.

There is a separating example. Admit `Neg (X : Type) : Type` with constructor `mk : (X → False) → Neg X`, then `B : Type` with `node : Neg B → B` and zero auxiliary IH slots for mk. Result A's certificate permits this. Packing f as `node (mk f)` and eliminating both views into `B → False` with minors `fun _ ih => ih` and `fun f => f` give `unpack : B → B → False`.

For `d x := unpack x x`, the closed term `d (pack d)` proves False. Checking that Neg itself was a valid *earlier declaration* does not prove that its parameter is positive. In particular a check for fresh block names in result indices and positivity tests on field types do not by themselves give the typed exchange of dependent fields needed by a canonical generator.

Construct the forward and inverse telescope substitutions and prove their action on the result indices, minor binders and RHS. See `kernel/src/inductive.rs` and `lab/ideas/kernel-soundness/nested-inductive-metatheory.md` §2.2.

## Metatheorems used by the contract

Each subsection below gives a **Statement and use** followed by its **Evidence and status**:

### Typing both endpoints, regularity, syntactic inversion for the introduction/elimination being observed and conversion at an equal type

**Proved for the base rules.** `Typing/Defs.lean::Defeq.left, Defeq.right, Defeq.regular`; `Typing/Inversion.lean::Defeq.{app_inv,lam_inv,forallE_inv,letE_inv,ctor_inv,recr_inv,quotMk_inv,quotLift_prem}`; `Typing/TypeEq.lean::TypeEq.conv, Defeq.snocConvTy`.

These expose the argument fit and form the new binder context. Definitional inversion and syntactic inversion have different inputs. Nested versions at changed constructors and recursors are part of Result A's syntactic development.

### Weakening under a binder, lifting and substituting through a dependent telescope, transporting along two pointwise definitionally equal substitutions

**Proved in the base.** `Typing/Substitution.lean::Defeq.wkFrom, Defeq.wk, Defeq.substitution, Defeq.inst_congr₂, Defeq.snocConv, SubstWF.lift, SubstWF.liftN`; `Typing/Context.lean::CtxWF.varLast, SubstWF.id, SubstWF.inst`; `Typing/Telescope.lean::SubstWF.append, Defeq.substitution_congr, TypeEq.substitution_congr`; `Metatheory/Injectivity.lean::TypeEq.instCongr`.

They justify capture extension, left/right domains, dependent spine congruence and opening. Their instantiations for the value relation and specialized translations are new.

### Transport a derivation to a genuine declaration prefix extension and under a level substitution; preserve level equality under arbitrary assignments

**Proved in the base.** `Typing/Map.lean::Defeq.map, CtxWF.map`, `Typing/InstLevel.lean::Defeq.instLevel, CtxWF.instLevel`, `Level/Quot/Basic.lean::Level.ext, Level.eval_inst`, `Level/Quot/Order.lean::Level.le_imax_iff`. Required for cache hits and universe signatures. The comparison/import of Rust levels must imply equality of these quotiented levels; low-level success contracts in `kernel/src/verified_{level,universe,level_subst}.rs` need a representation bridge.

### Strengthen scoped syntax to a known ancestor and reuse an inference, reduct or equality there

**Proved in specific forms, not a general value strengthening theorem.** `Checker/Fast/Instantiate.lean::FExpr.Denotes.strengthen, FExpr.Denotes.strengthenN` are about denotation; `Checker/Fast/Spec.lean::InferSpec.extend, RedSpec.extend, DefEqSpec.extend` require an ancestor, free-variable range and no loose bound variables.

The latter two require earlier full inference for the relevant source(s). `Checker/Fast/Infer.lean::prefixInfer, prefixDefEq` obtain that evidence. The value analogue, agreement on partial environments, dependency closure and prefix-locality of snapshot hits are **open**.

An inhabitant a of the omitted last domain gives a retraction by `SubstWF.inst` and `Defeq.substitution` when the endpoints and their type are weakened. A semantic argument from vacuous validity under h : False does not refute an unrestricted *syntactic* strengthening theorem. The contract needs neither such a theorem nor an arbitrary inhabitant.

### Successful infer-only yields another typing of the same, already typed source; checked application inference validates the submitted source

**Proved for metalean's expression algorithm** by `Checker/Fast/Infer.lean::infer, inferOnly, inferOnlyArgs` with `Checker/Fast/Spec.lean::InferSpec.app, InferOnlySpec.app, InferSpec.toOnly` and frontend coherence.

Uniqueness then identifies the types. The value cases, particularly `LamType`, a neutral projection prefix, and a type obtained under a pruned capture, require the new simultaneous proof. Backwards subject expansion from a typed reduct is false (the ill-typed β example above).

### Convert through reductions, binder and frame congruence without a common syntactic normal form

**Sufficient elementary lemmas proved in the base.** `Metatheory/SubjectReduction.lean::Frame.plug_defeq, Defeq.retype`, `Typing/Defs.lean::Defeq.{symm,trans,appDF,lamDF,forallEDF,eta,etaStruct,proofIrrel}`, `Metatheory/Conversion.lean::TypeEq.forallE_congr'`; see also `Checker/Fast/Spec.lean::RedSpec.trans, RedSpec.frame, DefEqSpec.ofRedSpec`.

A positive conversion proof can reduce either side and compose at its type. No global normalization, completeness of WHNF search or decision of definitional inequality is required. The limits on weak-head joinability and termination are proved below.

### Scope-respecting decoding, coherence of same value, stability of capture under fresh opening/substitution, conditional evaluation, typed readback, signature masks, and preservation by every cache operation

**New evaluator lemmas.** Specify them by the shape clauses, operation table and cache table above; prove them on the actual successful computations. `Checker/Fast/Coherence.lean::FExpr.Denotes.defeq` is a syntax-level precedent. A Rust ID, a set-model point, and a positive result without its call premises are each insufficient. Proving the value cases, including re-entry through inference while reducing, is the main verification work.

### Source features translated through core rules, including the arithmetic and projection computation used by the value machine

**Mixed.** Base structure typing/substitution/computation in `Typing/Structure.lean::Inductive.IsStructure.projTerm_hasType, projTerm_substCongr, rebuildTerm_hasType` and `Metatheory/SubjectReduction.lean::Inductive.IsStructure.projTerm_ctor_defeq`.

Base numeral/String typing and operation equations in `Checker/Acceleration/LiteralTyping.lean::Expr.natLit_typed, Expr.strLit_typed`, `Checker/Acceleration/Operations.lean::NatOpEq.ofClosed, BoolOpEq.ofClosed, NatOpEq.map, BoolOpEq.map`.

The general selector (including early fields), new η witness, operational saturation/permutation, implicit-package resolution, native authorization and concrete arithmetic refinement require the bridges in `lab/ideas/kernel-soundness/calculus-boundary.md`.

### Ordered admission, consistency extension for nested blocks, and executable refinement

**Base environment rules and base consistency proved** in the files above. Nested Result A is a paper proof for certified blocks. Neither the certificate generator nor the nested set interpretation, the value checker nor the safe Aeneas whole-executable refinement follows from it.

For refinement represent logical environments, expressions and cache entries by live IDs, prove exact-key lookup/rollback and operation correspondence, then show a successful Rust declaration stream gives the Lean success theorem for the same source prefix.

For success refinement alone a Rust success must have a matching successful Lean computation, including where a cache hit lets a bounded probe finish. Preserve the logical cache/budget trace or prove that erased steps can be simulated with sufficient fuel permitted by the Lean specification and that the resulting branch establishes the same acceptance. Equality of resource refusals and diagnostic order is a stronger operational specification.

## What weak-head reduction establishes

**Determinism and confluence of the baseline relation (paper proof).** Fix E. For two one-step derivations from the same term, inspect the source head and induct on the derivations into its selected subterm. An application frame selects its function alone. Root β requires that function to be a lambda, which has no step.

A recursor, quotient lift or quotient induction frame selects its major alone. Root iota requires the matching syntactic constructor, which has no step, and its RHS is fixed by the head and rule. The additional `recrMajor` presentation and a recursor `frame` agree by the induction hypothesis on the two major steps.

Let ζ and constant δ each have a unique RHS and admit no frame at that root. The other heads have no step. Thus successors are unique. Two finite paths from one term agree through the shorter path by induction on its length, so both endpoints reduce to the endpoint of the longer. See `Syntax/Reduction.lean` (`Frame`, `WHRed`, `WHRedS`).

This proof concerns the displayed relation. K-like substitution, function/structure η, proof irrelevance and native shortcuts each need their own typed witnesses in the executable. A positive typed path can be cached using `WHRedS.defeq`, and equality from two typed reductions can be composed. Even deterministic confluent WHRed does not characterize Defeq by joinability: two distinct variables p q : P with P : Prop are definitionally equal and both stuck.

Failed search, two different observed heads, and a resource limit yield no general negative equality theorem.

**A well-typed open β-loop (paper proof).** Take the ordinary declaration `P : Prop | step : P → P`. It is strictly positive, has one constructor with only a recursive field, and its return level is identically zero. The large-elimination criterion allows its recursor into Type.

Define `C : P → Type` by recursion with constant motive Type and minor `fun (_ : P) (X : Type) => X → Nat`. The minor receives the recursive field and its IH. In the well-formed context `a : P`, proof irrelevance gives `a ≡ P.step a : P`. Congruence under C followed by its constructor equation gives `D ≃ (D → Nat)` for `D := C a`.

Under `x : D` convert x to a function and apply it to x. Thus `δ := fun (x : D) => x x` has type D → Nat and by conversion also D. Then `δ δ : Nat` β-reduces to the very same application with δ expanded. This yields an infinite WHRed sequence and, by determinism, no weak-head normal form here.

No closed proof of P is required to form the open context. See `Syntax/Inductive/LargeElimination.lean`, `Typing/Defs.lean::Defeq.proofIrrel, Defeq.appDF, Defeq.lamDF` and `Syntax/Reduction.lean::WHRed.beta`. Finite successes suffice for the kernel. Failure to obtain WHNF within a budget can be cached as a strategy observation with the proper lifetime and budget semantics.

**Accessibility recursion.** On an ordinary well-typed core `Acc.rec` with a matching accessibility constructor as major, `WHRed.iota_defeq` covers the iota step even in an uninhabited open context. Use `WHRed.defeq` on a single step and `WHRedS.defeq` through a path.

A bare neutral major can be stuck; a K-like replacement, if applicable at all, requires its own same-instance witness. This resolves accessibility reduction at the calculus level. The term-by-term value implementation, including any rule or major expansion, still owes a simulation of each successful step. See `Metatheory/SubjectReduction.lean` (`WHRed.iota_defeq`, `WHRed.defeq`, `WHRedS.defeq`).

## Differences between the Lean kernel and `kernel/src/nbe.rs`

The Lean value kernel (`Metalean/Checker/Value/`) proves the nine operation contracts, declaration admission (including nested admissibility and environment-wide prefix witnesses), exact-key per-declaration memoisation, unified arbitrary-arity named heads (`VHead.head` / `KExpr.head`), source-order constructor/minor field permutations (`Perm`) in the core value kernel, generalized derived projections, verified literal and `Nat`-operation recognisers (`AccelVerify.lean`), and raw `Export.Decl` stream ingestion with post-certification of types, block shapes, and exported recursor computation rules (`Raw.lean`, `RawSound.lean`, runnable via `metalean value`).

`kernel/src/nbe.rs` uses flat n-ary neutral spines with projections as heads (`Head::Proj(Name, u32, V)`), lockstep λ checking against a known Π (`check_value`), dependency-ordered job scheduling, and stuck-projection conversion by receiver conversion (matching Lean). Sites 1, 2, 3 and 9 of the check-removal table above are already gone from Rust, leaving the other seven removable sites.

In the baseline Mathlib measurement (about 595 G instructions total, taken while nine removable sites remained in Rust), those checks accounted for:

- **Sites 1, 2 and 4 together** (body-type inference/comparison in `conv_lambdas` and `conv_eta`, plus the `congruent_body` cache ban at an opened λ body root, with sites 1 and 2 now removed from Rust and site 4 kept): **48 G** (72% of everything the eleven removals buy).
- **Sites 5 and 6** (non-K ι major fitting and quotient major fitting): **7 G**.
- **Site 11** (round-trip WHNF/readback rechecking in declaration certification and positivity): **5 G**.
- **Sites 7 and 10** (possibly-Prop constructor recheck in `project` and projecting-major recheck in `structure_eta`): **1 G**.
- **Site 12** (retyping generated recursors and rules): **nothing measurable**.

The table below lists the principal remaining differences between the Lean value kernel and `kernel/src/nbe.rs` across representation, reduction, forcing/search order, caches/keys, and checks performed, ranked by what closing each is worth (measured check-removal cost on Mathlib and significance for end-to-end equivalence).

Each subsection below is titled by **Rank & category**, followed by the **Lean value kernel** status, the **Rust kernel** status, and the **Side that changes and why**:

### **1. Checks & caches** (48 G / 72% of check removals in the baseline Mathlib measurement for sites 1, 2 and 4 together)

- **Lean value kernel (`Metalean/Checker/Value/`):** Omits sites 1, 2 and 4: `convM` aligns λ domains and recurses with strong `ConvPost` on separately typed bodies without inferring body types; `equal` stores only proved strong equalities, so hits at an opened λ body root are sound.
- **Rust kernel (`kernel/src/nbe.rs`):** Removes site 1 (`conv_lambdas` body-type check), proved via `CacheOK.equal` → `ConversionEvidence` → `derives_sound` → `conv_lam_core` on separately typed operands, and site 2 (`conv_eta` body-type operations, deleting `Engine::body_type`), proved via `Derives.convEta`/`Derives.convEtaR` and `Defeq.uniqTy`, while keeping site 4 (`congruent_body`). Without the `conv_eta` body-type check, the ill-typed eta control (`fun x : BoundaryA => (fun _ : F x => F x) BoundaryZero` vs axiom `F`, `kernel/tests/stock-defeq-lambdas.lean`) returns `true` in both orders on Leap as on stock Lean 4.36 (declaring that lambda as a definition is still rejected).
- **Side that changes and why:** **Rust (site 4 remains).** Site 1 is removed using the proved strong `equal`-cache chain (`CacheOK.equal` → `ConversionEvidence` → `derives_sound` → `conv_lam_core`), and site 2 (`conv_eta`) is removed using `Derives.convEta`/`Derives.convEtaR` and `Defeq.uniqTy`. Only site 4 (`congruent_body`) remains to be removed from this group. Lean's strong-cache design is already the target.

### **2. Caches & keys** (pruned captures, IDs, cross-declaration reuse)

- **Lean value kernel (`Metalean/Checker/Value/`):** Exact full-value structural keys (`KExpr`, complete `VEnv`, `VCtx` holding rigid variable types, `Val`) hashed via Lean's `@[computed_field]` `cachedHash` (compiler-generated `implemented_by`, value fixed by the logical formula) and compared by `cachedHash` fast-reject + structural `BEq` (intentionally no interned IDs on `KExpr`, no `withPtrEq`, and no user `unsafe`/`implemented_by`);

  fresh `Store` per declaration (shared across recursor computation rules); `equalCache` (strong `ConvPost`) and `unequalCache` (negative conversion cache, unreferenced by `StoreInv`, gated by `!st'.hitFuel`);

  both `withCache` and `withConvCache` skip recording when `hitFuel` is set, and sub-evaluation exhaustions in primary/auxiliary K-like reduction and native-`Nat` fallbacks fail or mark `hitFuel` (other speculative probes intentionally restore `hitFuel` at top level before falling through); no `incongruent` cache and no rollback;

  fuel is absent from `equalCache` keys (so warm-store hits at lower fuel depend on store history; cold-run fuel monotonicity is not proved either way).
- **Rust kernel (`kernel/src/nbe.rs`):** Interned `V`/`EnvId`/`List` IDs; dense 64-bit masked frames and sparse pruned environments (`Unused` slots, `exact_vars`, `fast_key_env`); persistent cross-declaration store (`ANY_SCOPE`, `const_infer`, `const_types`, `unfolded`, `rules`, `props`, `Slot.whnf_or_domain`, `Slot.red`, `closed`, lossy `insts`); `equal`/`unequal`/`incongruent` split by eager/lazy; speculative reduction trials with arena checkpoint/rollback.
- **Side that changes and why:** **Refinement / Lean proof layer (Rust keeps fast layout, Lean stays uninterned).** The Lean value kernel is the specification twin: it is aligned on core Lean acceptance and the main `nbe.rs` reduction-order paths without building interned handles into `KExpr` (so highly shared proof DAGs re-walk subtrees on structural `BEq`).

  Interned handles and "equal handles denote equal terms" belong to the Rust-to-Lean refinement layer alongside support/pruned-environment transport (including dependent type dependencies for inference), scope/prefix monotonicity for `ANY_SCOPE` and cross-declaration hits, rollback retention invariants, and the fuel/budget relation.

  Any Rust key found to lack a parametric soundness theorem (e.g., an under-keyed `ANY_SCOPE` or pruned inference hit) must be tightened in Rust.

### **3. Representation & checks** (recursor RHS, ι & quotient major fitting — 7 G)

- **Lean value kernel (`Metalean/Checker/Value/`):** Supports unified arbitrary-arity named heads (`KExpr.head` / `VHead.head`) and source-order field permutations (`Perm`) in the core value kernel, and accepts raw `Export.Decl` streams (`Raw.lean`, `RawSound.lean`) with post-certification of inductive/quotient types, block shapes, and exported recursor computation rules (via executable λ-wrappers for interleaved fields; wrapper-to-`Perm` correspondence is bridge 7).

  Two rule regimes exist across the two kernels: (i) the Lean value kernel checks supplied rule RHSs in `E'` by conversion against `fun params motives minors fields => redex` (so a self-redex passes reflexivity, harmlessly because the Lean kernel always computes with its own canonical ι-rules), and (ii) Rust instantiates levels and compares the supplied type and each rule RHS structurally against the generated terms via `same_term` (`kernel/src/inductive.rs`, rejecting self-redexes and β-expansions).

  Omits non-K ι major fitting (site 5) and quotient major fitting (site 6) because `Val.Rep` fixes the matched canonical constructor/quotient head and typed redex inversion supplies the equalities.
- **Rust kernel (`kernel/src/nbe.rs`):** Accepts raw `Export.Decl` / frozen term nodes; every inductive, constructor, recursor and quotient is a `Head::Const(Name, List, Class)` usable at any partial arity; evaluates installed `rule.rhs` expressions on source-order arguments and replays trailing spine applications (comparing supplied types and RHSs structurally via `same_term`, `kernel/src/inductive.rs`); still performs non-K ι major fitting (site 5) and quotient major fitting (site 6).
- **Side that changes and why:** **Both (proof in Lean, then remove sites 5–6 in Rust).** Lean must relate Rust's generated `rule.rhs` execution (including dependent field exchange and auxiliary IH selection) to Lean's canonical permuted ι; once matched and `Val.Rep` covers Rust's `rule.rhs` execution, Rust drops sites 5 and 6 for 7 G.

### **4. Checks** (round-trip WHNF/readback recheck — 5 G)

- **Lean value kernel (`Metalean/Checker/Value/`):** `NoRec` checks inductive headers/positivity directly on `KExpr` without round-trip rechecking; the value machine's `whnfM`/`quoteM` is not yet used inside a family-only stage;

  raw inductive analysis runs as an untrusted proposer with primary syntactic uniformity, nested replacement, and constructor telescope peeling, whose submitted inductive and constructor types are post-certified via `checkKTermType` (admission currently disagrees with `kernel/src/inductive.rs` in both directions on steps 2–10 pending `lab/ideas/kernel-soundness/inductive-admission.md`; see bridge 7).
- **Rust kernel (`kernel/src/nbe.rs`):** `Checker::certify` and inductive positivity still recheck WHNF/readback round-trips (site 11).
- **Side that changes and why:** **Both (family-only value stage in Lean, then remove site 11 in Rust).** Parameterizing value WHNF/readback by the family-only rule stage (and partitioning/avoiding cross-stage cache hits) justifies removing site 11 in Rust for 5 G.

### **5. Checks & reduction** (generalized projections & structure η — 1 G)

- **Lean value kernel (`Metalean/Checker/Value/`):** Supports generalized derived projections (`KExpr.proj` via `PUnit` fallback recursor) on unindexed single-constructor blocks with recursive/nested fields, and omits constructor recheck (site 7) and projecting-major η recheck (site 10) for legal selectors;

  `whnfM` expands non-constructor structure majors into projections of the unreduced major *before* forcing the major (matching `nbe.rs`), using head-wide `isStructure` + `!kLevelEq l 0` (differing from Rust's positivity check on polymorphic `Sort u`); stuck `.proj` keeps the unreduced receiver (preserving `sameHead`);

  `convWildcardM` fast-rejects non-structure elements (`cannotBeStructureElem`) before inferring types for structure η, handles empty structures directly, and for non-empty structures requires a matching constructor on one side (`isMatchingStructCtor`).
- **Rust kernel (`kernel/src/nbe.rs`):** Uses `Head::Proj(Name, u32, V)` as a flat spine head (matching Lean on stuck-projection conversion by receiver conversion), replacing a stuck projection's receiver with its reduced form when changed (`kernel/src/nbe.rs`); still rechecks possibly-Prop constructors in `project` (site 7) and projecting majors in `structure_eta` (site 10);

  expands non-constructor structure majors *before* forcing the major (`kernel/src/nbe.rs`) and restricts propositional recursor expansion to `And`; ordinary `conv_structure_eta` requires a visible constructor on one side with a separate `conv_unit` check.
- **Side that changes and why:** **Both.** Lean aligns its projection head/spine representation (`Head::Proj` with residual spine) and proves the `And`/polymorphic-level η variants (or both converge on one η schedule). Once Rust's selector legality and `nonrec_structure` check are bridged to Lean's generalized projection theorem, Rust can drop sites 7 and 10 for 1 G.

### **6. Forcing & search order** (spines, masks, hints, batched traversal, lockstep `check_value`)

- **Lean value kernel (`Metalean/Checker/Value/`):** Single-step `evalM`/`inferM`; snoc-order neutral spines (`List Val`) compared left-to-right (`all2ListStore`); compares every argument in a spine; `convM` checks same-head `.recr` congruence (`convRecrPreM`, unbudgeted) before `whnfM false` to avoid unrolling fuel-indexed recursors whose minor closures differ only in unused captured variables;

  `(.lam, .lam)` peels binders directly without per-binder `convProofIrrelM` (matching `nbe.rs::conv_lambdas`, leaving proof irrelevance for the innermost body); `convSameHeadDefM` runs before `convProofIrrelM` (matching `conv` running `same_head` before `proof_irrelevant` in `kernel/src/nbe.rs`), checking zero-reduction structural/`equalCache` spine congruence (`spEqualCached`) before falling back to `runSameHeadProbe`;

  `runSameHeadProbe` resets a 2,048-step `probeLeft` budget per non-identical outer spine argument at top level (sharing the remainder when nested, charging both cache-missing conversions and reducible `whnfM` head reductions via `chargeWhnfProbe`, unwinding immediately via `probeAborted`, and restoring `hitFuel` at top level before falling through to unfolding);

  `convProofIrrelM` returns `Option Bool` and stops immediately on unequal propositions without unfolding proofs (matching `nbe.rs`, using syntactic `Val.isKnownNonProp`); `Export.Hints` maps to δ-height order (`opaque` = 0 < `regular h` = `h + 1` for all `u32` heights `0..2^32-1` < `abbrev` = `2^32 + 1`, ordering strictly on all `u32` heights); `checkDecl` infers the full definition/theorem body type and converts against the declared type;

  known strategy gap on deep algebraic typeclass diamonds (e.g., Mathlib's `FiniteGaloisIntermediateField` stalls in `convM`).
- **Rust kernel (`kernel/src/nbe.rs`):** Batches λ/let/app traversal and direct β-redex inference; flat contiguous n-ary spines (`Spine { start, len }`) compared left-to-right with shared-prefix skip; `Signature` bitmasks skip proof arguments (`argument_props`) and absent arguments (`absent_arguments`);

  unfolding hints (`(u8, u32)` `delta_rank`), `reduces_first` (unfolding projections out of definitions before head comparison), `congruent` + per-outer-argument `probe_spines` (`PROBE_BUDGET = 2048` on positive rank) with an affirmative-only spine-chain shortcut (`congruent_chain`, allowing at most `self.s.vals.len()` descents) between them when `same_head` holds at positive rank and `congruent` returns false with `budget == 0`, `!unfolded`, and `self.probe.is_none()` (walking neutral pairs with `same_head` and equal spine lengths, skipping identical argument handles and pairs accepted by `absent_pair`, where `absent_pair` checks equal constant definition heads and equal spine lengths up to 64 and permits differing argument handles only where `absent_arguments` marks the slot unused in both the body and residual type of an exposed, safe, non-partial definition, returning true when no differing pair remains, descending into the single differing pair when one remains, and returning false when a pair is not two neutrals with the same head and spine length, on a second differing pair, or on exhausted fuel, so `conv_delta` returns `Step::Done(true)` to end the comparison as equal on match and falls through to `probe_spines` on miss), `same_closure` shortcuts (with pruned environments), eager/lazy δ split; `conv` runs `same_head` before `proof_irrelevant`; `check_value` checks a λ against a known Π in lockstep rather than inferring the full λ type first;

  `Env` jobs run in dependency order with heartbeat/depth limits.
- **Side that changes and why:** **Proof simulation + selective Lean alignment.** Search heuristics (batching, `reduces_first`, `congruent` probes, affirmative-only `congruent_chain` through `absent_pair`, `same_closure`, eager/lazy split) stay in Rust and are justified by simulation/soundness rather than copied into Lean. Left-to-right spine comparison, hint-directed δ priority, per-outer-argument 2,048-step probing (charging both conversion and WHNF head steps with immediate unwind), and running same-head probes before proof irrelevance are aligned.

  Rust's `argument_props` skipping is justified via `SubstEq.of_proof_or_eq`; `absent_arguments` skipping requires an insensitivity theorem at partial arity (or comparing/unfolding until proved). Lockstep `check_value` is sound via `Defeq.lamDF` and worth mirroring in Lean if it simplifies refinement.

### **7. Reduction** (K-like reduction, persistent locals, native arithmetic & literals)

- **Lean value kernel (`Metalean/Checker/Value/`):** Primary K-like checks the declaration-time `kI.isK` flag (single primary sort, no auxiliary views, declared zero level, sole fieldless constructor), compares computed constructor indices with redex indices, fails with `none` on index-evaluation or conversion exhaustion, and leaves the redex stuck on definite mismatch (no fallback);

  auxiliary K-like checks instantiated zero level and empty IH slots, marks `hitFuel` on sub-evaluation exhaustion, and falls through to forcing the major on mismatch; bound variables use binder levels only and `let` substitutes immediately (no persistent `Head::Local`);

  native `Nat` binops under lazy δ are gated by `va.isClosed && vb.isClosed` (`Val.isClosed` checks neutral trees with no `VHead.var`, excluding closures and inspecting only the receiver `vmaj` of `VHead.structProj` while ignoring its saved parameter array `vps`) so open terms do not force WHNF while closed neutral constants compute natively;

  `Checker/Value/AccelVerify.lean` proves structural recognisers for `Nat`, `Bool`, `Char`, `List`, `String.ofList` (`verifyStrAccel_sound`), and seven schema-based binary `Nat` ops (`add`, `sub`, `mul`, `pow`, `beq`, `ble`, `shiftLeft`) yielding `NatOpEq` / `BoolOpEq` / `KStrAccel.Valid`.
- **Rust kernel (`kernel/src/nbe.rs`):** K-like uses a declaration-time flag (single sort, declared zero level), constructs a candidate from the major's inferred type and leaves the redex stuck if the check fails; maintains persistent `Head::Local(u32)` with immutable local contexts (`local_ids`, `local_eval`, `local_infer`) for the term-level interface; native `BigUint` arithmetic covers all 14 `Nat.*` ops using checked equation schemas (`kernel/src/native.rs`) with 32-bit/128 MiB caps on `pow`/`shiftLeft` and cached `string_schema` expansion.
- **Side that changes and why:** **Both (mostly Lean value-checker coverage).** Lean needs persistent locals only if refining the term-level `Checker` API (not needed for closed declaration streams). K-like differences are both sound (simulation handles either, or Lean adds the declared-flag fast path).

  For the standalone Lean value checker (`Checker/Value/AccelVerify.lean`), seven primitive-recursive `Nat` ops are accelerated by checked conversion equations, while the Rust refinement model already proves all 14 `Nat` ops via checked equation schemas (`kernel/src/native.rs`, `theory/Model/Native/Ops.lean`, `Layered/Stateful/Native/Sound.lean`).

### **8. Checks** (generated recursor/rule retyping — site 12; checked bound lookup — site 8; admission consistency)

- **Lean value kernel (`Metalean/Checker/Value/`):** Core positional kernel does not retype generated recursors/rules (proves canonical builders directly), while the raw front end checks submitted recursor types and rule equalities in `E'`; `inferM` relies on `EnvTyped` for bound lookup (no raw-capture re-entry);

  `checkDecls` (`Checker/Value/Check.lean`, returning `Option KEnv`) checks zero-capable nested blocks with `checkZeroIhChildren` and computed and verified zero ranks, and `checkRawDecls` (`Checker/Value/Raw.lean`) returns `Except Failure RawState`;

  separately, `Metalean.consistency` (`SetSemantics/Consistency/Main.lean`) proves set-theoretic consistency for every well-formed, axiom-free extension of `ClassicalEnv.E` whose inductive blocks satisfy `Entry.SetSupported` (ordinary small blocks and genuinely nested `NestedSupported₀` blocks, `SetSemantics/Consistency/Extension.lean`);

  raw admission enforces steps 1–13 of `lab/ideas/kernel-soundness/inductive-admission.md` (including source β/ζ/δ `exposeHead`, `isRec` structure-shortcut gating, canonical recursor generation/restoration in `C`/`R₀`, exact `eqProjExpr` matching, canonical `Eq`/quotient signatures, the 23-name reserved manifest, and exact `Except Bool` fuel-exhaustion tracking).

  `init-prelude` and `mathlib-5k` pass `metalean value` end to end.
- **Rust kernel (`kernel/src/nbe.rs`):** Still retypes generated recursors/rules (site 12, nothing measurable on Mathlib); retains checked bound lookup (site 8) because `checked_type` can re-enter full inference on an unchecked closure capture; accepts `unsafe`/`partial` declarations isolated from safe ones and `Prop`-valued nested blocks.
- **Side that changes and why:** **Lean (raw generator) / Keep site 8 in Rust.** Site 12 buys nothing measurable and can stay in Rust until the raw generator correspondence is proved. Site 8 **stays** in Rust unless `checked_type` stops re-entering full inference on unchecked captures.

  `Metalean.consistency` covers well-formed, axiom-free `Entry.SetSupported` extensions of `ClassicalEnv.E` (ordinary small blocks and genuinely nested `NestedSupported₀` blocks, including level-zero and `Prop`-valued nested blocks), while `Check.lean` separately implements the executable zero-capable nested checks via `checkZeroIhChildren` and computed and verified zero ranks.

## Open bridges and their cost

The ordering below is a qualitative order of speed exposure. Only the cited native workload has a timing bound. A semantic bridge can be mandatory for correctness even when its absence costs little per comparison.

Each subsection below gives the **Priority and open statement** followed by the **Nearest justified technique and cost**:

### 1. Native reference, arithmetic and bigint refinement

A successful authorized computation must equal ordinary core computation on the same expanded operands, including bounds and exceptional inputs. In the standalone Lean value checker (`Checker/Value/AccelVerify.lean`), seven `Nat` operations are accelerated, while the Rust kernel and refinement proof cover all fourteen `Nat` operations via checked equation schemas (`kernel/src/native.rs`, `theory/Model/Native/Ops.lean`, `Layered/Stateful/Native/Sound.lean`).

All fourteen native `Nat` operations stay enabled and are proved by checked equation schemas in the Rust refinement model (no seven equations are owed there). Measured on proof-by-computation slices, three cases exceed 60 seconds with native `Nat.mod` off. This is workload evidence for native arithmetic, not a measured speedup of any check deletion.

### 2. Simultaneous value evaluation, checked and infer-only typing, suspension, typed quote and dependent-capture transport

A success on the compact key must work for every agreeing full substitution including implicit type dependencies.

Start the value proof with the full environment, actual arguments, exact scope and visible stage. Carry generic body typings and the instantiable codomain, or check the body where its typing is required. This holds more capture data, loses cross-capture hits and can add argument lookups or full body inference. Exact keys remove the compact-support obligation but still require the basic evaluator proof. The substitution checker supplies a proved expression-level reference.

### 3. Strong speculative hits, signatures and spine transport

Every positive producer and visited pair must satisfy strong DefEqSpec independently of the demand path. Each proof or absent bit must imply the needed telescope proposition or residual equation at this arity.

Use structural comparison and strong hits only at justified worlds. Align prefixes before a homogeneous comparison. Compare an unproved skipped argument or unfold the definition. Costs one extra argument comparison per such unequal-ID slot or an unfold, plus lost probe hits. The 2,048-step per-argument bound limits an attempt and gives no typical cost.

### 4. Cross-declaration, universe, stage and rollback reuse

Show exact bindings and live generations, correctness of compact universe comparison/substitution for every valuation, and predecessor-local support of batch successes.

Use exact stage, level assignment and checked predecessor, and an exact all-valuation level decision procedure with proved semantics. Recreate the store at an unproved boundary, or replay a job in its predecessor. This loses warm entries, symbolic level fast paths or parallel work. Neither checking a few assignments nor raw identity of two different substitutions proves level equality.

### 5. General selectors, revised structure η, literal/implicit-package and saturation translations

Establish typing and computation of the *actual* specialized selector, constructor, dependent prior selectors, residual eliminations and any hidden helper in its permitted world.

Use the certified recursor expansion when available and account for each implicit declaration (including a modeled unit family if a dummy motive uses one). Retain per-use legality and literal checks, use ordinary constructor expansion, or decline unsupported cases. Costs include a recursor operation per projection and repeated field/package checking. A check of a selector's type alone cannot certify its equation.

### 6. Canonical nested generator and staged reduction/readback

Produce the typed forward and inverse field substitutions and identify the actual recursors and rules in every view, including nested-of-nested containers. For consistency, the positional nested consistency check runs on the family-only `NoRec` judgment in the real dependent contexts (`Check.lean`, `NestedSound.lean`) and feeds the set model (`NestedInductive.lean`, `NestedModel.lean`).

Declared boundary of the family-only `NoRec` inferrer (`NoRec.lean`): raw literals (`natLit`, `strLit`) and projections (`proj`) are declined by `noRecInfer`. In `checkPosOrdFields`, `checkPosIdxDomains`, and `stepPosState`, a syntactic fast path tests `kExprNoOcc` / `kExprAvoidsFields` before calling `noRecWhnfType` (justified by substitution reflexivity on the container's `InductiveBlockWF`), so clean ordinary fields containing raw `Nat` literals (such as `Aeneas.Data.ListN.Test.E`'s `GoodSlice.bound` field `∀ leng, leng ≤ 2 ^ 64 - 1`) are accepted without running `noRecInfer`.

Retain post-generation checks and exact restricted stages while constructing the correspondence; restrict acceptance to certified presentations when it cannot be established. Retyping is additional work per declaration and alone cannot prove a generated equation canonical.

### 7. Raw source translation, source correspondence, and driver boundary (T1, T2)

The raw checker compares supplied recursor syntax with a generated public package, typechecks generated signatures in `C` and rule/redex types in `R₀`, and certifies original `Eq` and quotient signatures (`Raw.lean`, `RawSound.lean`, `Admission.lean`). The positional evaluator computes from its checked block.

Submitted level scope, faithful source translation, kept index syntax, typed field exchange, the installed public computation equation, elimination-mode correspondence, and file-driver refinement are distinct obligations. The remaining explicit `partial def` in `Checker/Value/` is the translating traversal `translateExportExpr` (with `goMemo` keyed by `(depth, Export.HashExpr)`).

Declared open (not currently worked on):

- (a) **hidden index telescope syntax** (`Checker/Value/Raw.lean`, `generateBlockRecs`): when a former's index telescope sits behind a definition (`Tail : Type 1 := (i : (let X : Type := Nat; X)) → Type; T : Tail`), `generateBlockRecs` takes the motive's index domains from `quoteM` readback rather than the unreduced source spelling;
- (b) **exhaustion-bit loss** in `Checker/Value/NoRec.lean`;
- (c) **source correspondence**: (i) thinning and inverse field exchanges (`buildPermCtorWrapper`, `buildPermRecrWrapper`) against canonical `Perm` substitutions, (ii) generated public rule against the installed positional ι step (`checkIndRecRulesPost` was deleted without a successor, so nothing currently relates the generated public rule to the positional ι step or exercises permutation wrappers' computation), (iii) auxiliary views against the actual earlier family, and (iv) source `only_prop` against `KInductive.largeElim`;
- (d) **driver and parser boundary** (`Export/Driver.lean`, `Export/Basic.lean`, `Main.runValue`): the mechanized theorem covers `checkRawStreamRun` on the `List`/`Except` instance, leaving the channel `ForIn` adapter, two-pass `lastUse` scan, and NDJSON parser unproved.

Keep post-checks on submitted inductive shapes, staged visibility, former/constructor/recursor types, `TableOK`, and `AccelTableOK`. Making `translateExportExpr` total and proving `RawDenotes` closes faithful source translation; the remaining items stay explicitly listed as open obligations above.

### 8. Coverage of nested admission and whole-executable Aeneas refinement

Show that accepted blocks meet the public presentation criterion, including membership induction at every zero valuation, and simulate successful Rust streams including storage and bounded cache behavior.

Restrict the consistency theorem to the modeled fragment or give only a derivability claim for the larger class. Limit executable trust claims to refined operations and check the remainder with a certified checker if one exists for the fragment. These determine coverage and trust. There is no measured hot-loop cost or runtime check that substitutes for either proof.

**Evidence scope.** The baseline theorem statements, expression-checker specifications, positive and negative Rust branches, store and rollback code, unsafe-block tests, declaration stages and set-model boundary were checked in source at the cited revisions. The conditional redundancies and the two results about weak-head reduction above are paper deductions.

Implementation-wide value soundness, unrestricted syntactic strengthening, the general feature/generator bridges, coverage of executable nested admission by the set model, reachability of arbitrary raw states from safe declaration streams and end-to-end Aeneas refinement have not been established here. Performance figures come from the cited report.
