# Stateful layer: milestone 1c, soundness of an inductive block

This file is the paper plan of milestone 1c of the [stateful layer plan](stateful-layer-plan.md): the inductive-block arm of the model's soundness. It is theory only. It speaks of a well-formed environment of the calculus, an abstract list of rows, and judgments; it does not mention the Rust state, handles or caches.

Lean line references are to the revision `4a07cef17c`: `M/` is `kernel/verification/metalean/Metalean/`, `L/` is `kernel/verification/refinement/layered/Layered/`, `T/` is `kernel/verification/refinement/theory/SessionTheory/`. Rust references are to `kernel/src` at `fd7185ea7f` (the `kernel/` tree of `origin/main` `5871502385`). "IT n" is section n of the signed [inductive theory plan](inductive-theory.md), whose Rust references are at `574a24aeff`. Each claim is marked *read* (file and line read for this plan), *measured* (a command), *signed* (taken from the signed plan without re-reading its sources) or *inferred*. The statements are over the calculus and abstract rows and do not depend on a kernel revision. The Rust lines are evidence for what the block's checks are; the three that the support half rests on (`group_order`, `has_own_prefix`, `replace_uncached`) are to be read again at whatever kernel the proof is finally stamped against.

This milestone is proved in Lean ([stateful-layer-plan.md](stateful-layer-plan.md) §4). The Lean text below is the plan the proof followed; where the two differ, the Lean stands. Lean references of section 1 are at the revision `6204f4b7d8` unless a line says otherwise, Rust references at `fd7185ea7f`.

## 0. What is settled and what is not

### 0.1 The arm has two halves

For a block the model accepts, soundness needs two facts about the positional block `I` that the rows denote over the predecessor environment `E₀`.

1. **Well-formedness:** `InductiveBlockWF E₀ I`, with the rows bound to the heads of `E₀.snoc (.inductive I)` and the installed recursor rules typed and equal to the calculus's computation rule. This is what `EnvWF` asks of an inductive entry and nothing more (`EntryWF.inductive`, `M/Typing/Env/Defs.lean:41-43`; *read*).
2. **Model support:** `Entry.SetSupported E₀ (.inductive I)` (`M/SetSemantics/Consistency/Extension.lean:67-69`; *read*), which is `I.SetSmall E₀` for a block without nested occurrences and `I.NestedSupported₀ E₀` for a nested one.

The second half is not optional. `InductiveBlockWF` has no positivity condition and no bound on field universes (`M/Typing/Defs.lean:774-845`; *read*: `FieldWF` is "no `I.LevelOK` bound"), so a well-formed environment can be inconsistent. The calculus's consistency theorem takes support at every entry as a hypothesis (`Con`, `M/SetSemantics/Consistency/Main.lean:52-60`; *read*). So `K_consistent` of milestone 1a says something only if `Sound` carries support for every checked block. Under the signed end statement the same support is a hypothesis the caller supplies (`KernelConsistentStmt`, `EndStatement/Statement.lean:1173-1182`; *read*), and the layered trunk's audited claims derive it from the run (`m1_entry_stream_sound`, `audit/ReleaseAudit/Claims.lean:31-40`; *read*). This plan therefore proves both halves, and states them as separate theorems so that the first does not wait on the second.

### 0.2 Settled

- **Well-formedness, for flat and nested blocks in every universe.** No clause of `InductiveBlockWF` depends on whether the block's level can be zero. The only level condition of a nested sort is `AuxSortWF.relevance`, which follows from the kernel's equality test of the container's level with the block's (`check_container_levels`, `inductive.rs:3084-3116`; *read*). The paper proof is the signed plan, IT 1 to 11, down to named lemmas. Section 3 below re-cuts its statement to the abstract interface and lists what changes.
- **Support for a flat block.** Three short lemmas from the same evidence (section 4).
- **The set model itself**, for nested blocks at positive level and at level zero: `Env.Model.addNestedInductive` takes `NestedSupported₀` (`M/SetSemantics/Consistency/NestedModel.lean:3090`, used at `Extension.lean:108`; *read*; no `sorry` in `M/SetSemantics` or `M/Typing/NestedSupported.lean`, *measured* by grep).

### 0.3 Support for a nested block whose level can be zero: settled by Gregor (decision (a))

No hypothesis of this plan is left to a caller. Where the mathematics does not give a fact about every block the kernel accepts, the kernel checks it, and the plan proves that the check gives the fact. **Gregor decided the zero-rank question in favour of option (a):** when all containers of a zero-capable nested block are ordinary (`∀ a ∈ reg, container(a).nested = 0`), no new kernel check is needed and the existing `group_order` + `has_own_prefix` supply the rank (N7a); when a zero-capable nested block has at least one nested container (`∃ a ∈ reg, container(a).nested > 0`), the kernel runs the confined check R1–R4 below and N7b + N8 supply the rank. Option (b) (replacing R1–R4 by new metatheory) remains recorded in 0.5 as a possible later replacement.

**What the model needs.** For a nested block whose level is zero at some valuation (a block in `Prop`, or at `Sort u`, `Sort (imax u v)` and the like), `NestedSupported₀` asks for `NestedZeroGraph` (`M/Typing/NestedSupported.lean:626-677`, required by `:692-697`; *read*): the table of container states is injective; there is a rank on the states such that every ordinary-child edge out of a primary member of a state's family goes to a lower state, and every edge out of an auxiliary member of the family is either matched by an induction-hypothesis slot of that earlier container or goes to a lower state; and every induction-hypothesis slot of the new block matches a child or a native recursive field of its container state.

**Why the split (no new check for all-ordinary containers; confined check R1–R4 for nested containers).**
- The Lean value kernel searches for a rank and declines the block when the search fails (`computeZeroRanks`, `verifyZeroRanks`, `M/Checker/Value/Check.lean:1526-1563`, `:1612-1618`; *read*).
- The layered bridge from the Rust derives support only at positive level (`nested_block_admit_and_setSupported`, `L/Check/NestedSetSupported.lean:446`, header `:21-27`; *read*).
- `group_order` (`inductive.rs:2669-2766`, called for every block at `:3768`; *read*) already orders all groups whose container is ordinary (`*nested == 0`), refuses a cycle across groups, and refuses an own-prefix parameter (`has_own_prefix`, `:2465-2482`, `:2689`, `:2762`). When every container in the block is ordinary, no intra-group unbacked edge can exist (proved via the syntactic `Mask` relation in N7a), so its dependency ordering yields `NestedZeroGraph.rank`. The returning source run supplies the queue invariant via the checked edge count in [M3 §2.2](stateful-layer-m3-inductive.md#22-stage-by-stage).
- However, `group_order` exempts groups of nested containers as sources and as targets (`:2701-2703`, `:2714`). When a zero-capable block has at least one nested container, proving a rank without a kernel check reduces to a missing metatheory piece that Metalean's set model does not supply (0.5).

**The confined check (R1–R4).** It runs **only** on a block with nested occurrences whose result level the kernel does not find positive at every valuation (`!positive`) **and** at least one of whose registry containers is itself nested (`∃ a ∈ reg, container(a).nested > 0`). When triggered, it runs across all groups of the block (both ordinary-container and nested-container groups, since a nested container's template can reference ordinary-container groups): a group is the auxiliaries the kernel allocates for one nested occurrence, one for each member of the container's mutual block at the same levels and parameters.
- **R1. Templates.** For each group `G` with container block `K`: if `K` has no nested occurrence of its own, the template of `G` is `K`'s stored constructors. Otherwise the kernel runs its own discovery on `K`'s stored constructors, with `K`'s parameters as locals; the template is the auxiliaries this finds, each with its occurrence over `K`'s parameters, and the expanded constructor types of `K`'s members and of those auxiliaries. In this run the members of `K`'s own block are never taken as a container, as they were not when `K` was installed.
- **R2. Family.** Each template auxiliary's occurrence is instantiated at `G`'s levels and parameters, by the same level copy and parameter substitution the replacement uses, and looked up among the block's entries by the kernel's occurrence key. If one is missing, the block is refused; this includes the case where the level copy, applied once more on the template's path than on the block's, gives a level tree the key does not identify with the block's. The *family* of `G` is its own members and these entries.
- **R3. Matched mentions.** Take a family member of `G`, one of its constructors, and one field. If that field of the template constructor ends, after its products are peeled syntactically, in a member of `K`'s block or in a template auxiliary `τ`, and the same field of the block's auxiliary constructor ends, likewise, in the auxiliary of the entry that `τ` instantiates to (for a member of `K`'s block, the member of `G`), then that one mention, the head constant of the peeled field, is *matched*. No reduction is used. The domains of the peeled products and the arguments of the head are still searched for other auxiliaries.
- **R4. Order.** Every other occurrence of an auxiliary of an entry `e'` in a field of a family member of `G` is a constraint: the group of `e'` lies below `G`. A constraint from `G` to itself refuses the block. The kernel sorts all groups of the block topologically by the constraints and refuses the block when there is a cycle.

`group_order` (`inductive.rs:2669-2766`; *read*) supplies the all-ordinary group order, and confined R1–R4 is implemented in `Nested::check_zero_rank` (`inductive.rs:2488-2516`, called from `generate_nested` at `:3784`) and `Nested::check_zero_rank_inner` (`:2519-2565`, with its family builders `zero_rank_ordinary_family` `:2567-2590` and `zero_rank_nested_family` `:2592-2663`: R1 at `:2602-2638` via `Nested::new_template` `:2376-2384`, `fresh_local_name` `:2432-2442`, and `skip_containers` at `:3628`; R2 at `:2639-2650` with `find_nested_key` `:3400-3410`; R3 & R4 called at `:2561-2564` and implemented by the free functions `zero_rank_scan_family` `:3370-3398`, `zero_rank_peel_domains` `:3412-3435`, `zero_rank_scan_ctor` `:3438-3469`, `zero_rank_scan_field` `:3471-3537` and `zero_rank_check_acyclic` `:3539-3567`; *read*). A log-only probe over the corpora found that Mathlib and Init have no zero-capable nested block at all, and of the fifteen such blocks in the regression suite and one in the arena tests, only two have a nested container (both valid Lean, which R1–R4 accepts) and none has an unmatched edge inside a group (*measured* by the kernel lead, recounted from the raw rows). Thus `block_supported` holds for every block the kernel accepts — via N7a when all containers are ordinary and via N7b + N8 when any container is nested — with no unproved premise.

**What the confined check may refuse.** Blocks whose containers are all ordinary never run R1–R4 and are unaffected. On a zero-capable nested block with at least one nested container, the substantive refusals are: a cycle of unmatched mentions among its groups (`inductive.rs:3516, 3564`), a container hiding its recursion behind a definition so that R3 does not see it, or an R2 lookup mismatch (`:2646`); we expect the first never to happen for a well-typed block and the third never to happen at all. The implementation also has defensive `Err` returns for structural invariant mismatches (`:2534-2546, 2580, 2608-2615, 3381, 3422-3429, 3454-3463`), local template-name exhaustion (`:2438`), and errors propagated from the template run (`new_template` / `checked_local`, `replace_ctors`, `copy_levels`, `instantiate_params`); these are expected to be unreachable on any block that has passed `generate_auxiliary` (not proved, and sound if ever hit).

**The two facts the proof of the rank uses**, both settled:
1. *Two registry entries can be one state.* The kernel compares universe levels in an occurrence by their structure, so `max u v` and `max v u` give two registry entries (`same_level`, `nested_key.rs:9-25`; test `nested_keys_compare_levels_by_structure`, `inductive.rs:5028-5041`; *read*), while the calculus's levels are a quotient and the two entries have one state. Entries of one state can have different exits, so the table is not cut down to distinct states: it has one row per registry entry, the certificate does not ask it to be injective, and the rank is stated per group ([metalean-rank.md](stateful-layer-m1c/metalean-rank.md)).
2. *A child's target is mentioned.* A child of a state is a recursive exit of the expanded auxiliary constructor, and the exit's target is a private family that no declaration of the predecessor mentions. The walk reaches it from the written field by head exposure (β, ζ, δ at predecessor definitions; IT, "Scope"), and none of these steps creates a constant that is in neither the term nor a predecessor definition. So the target's auxiliary occurs in the replaced field (N5′). The argument is on the walk, which is syntax in `BlockLayoutPos`, and not on the conversion judgment.

### 0.5 Why all-ordinary needs no check, and option (b) as a possible later replacement

Both reviewers worked separately on replacing 0.3's kernel check by a pure proof with the kernel unchanged. The result: it succeeds for blocks whose containers are all ordinary (which is why 0.3 confines R1–R4 to blocks with a nested container, and section 5 proves the all-ordinary case directly as N7a), and for a block with a nested container it reduces to one missing metatheory piece, which Metalean's set model does not supply. Gregor chose **option (a)** (confined R1–R4 of 0.3) for this proof; **option (b)** below is kept on record as a possible later replacement if we ever wish to drop R1–R4 from the kernel.

**All containers ordinary: no new check is needed (proved as N7a).** A rank is the kernel's `group_order` position. Between two groups the order gives the inequality (N5′). Inside a group there is no unbacked edge: an occurrence of the group's own auxiliary in an instantiated field lies inside a parameter (impossible by AST size), straddles a parameter (refused by `has_own_prefix`, `inductive.rs:2465-2482`), or comes from a literal mention in the container's field, which the container's own walk discarded by head steps that the instance's walk repeats, because head exposure commutes with the substitution of parameters and with the replacement of occurrences. The second reviewer's syntactic relation `Mask` (section 5, N7a) states this in a few lines and uses no typing. N7a consumes this order at tree level. M3 supplies it from the physical traversal.

**The model cannot do without the rank.** `rank` is used at one site (`BOf_subset_YCand`, `NestedZero.lean:2835`). Without acyclicity of the unbacked edges the statement there is false: with one state `C a₀` whose field is convertible to the state itself, the auxiliary recursor at motives `False` proves `C a₀ → False`, while the installed `C` at that parameter can be inhabited. Seen from the model: the installed fibres solve the equations of the joint system, and each is the least solution of its own equation given the others; that makes them the joint least solution only when the dependency has no cycle (`x = y`, `y = x`). No set-theoretic rank on propositions can replace it, since `propext` identifies `C α` with `α` whenever they are equivalent.

**No counterexample.** Every cyclic shape either contains itself as a subterm, puts a container under one of its own parameters (refused by positivity), is an own-prefix shape, or is the container's own nested recursion, which is backed.

**A nested container — option (b) (possible later replacement).** A container can apply one of its parameters (`F (F α)`), and the parameter can be a partially applied inductive type declared after the container. The unfolding then grows in size, in head position and as a multiset of constants (`K₀ (D (D id)) P`, with `K₀ (F) (α) | mk : ListP (K₀ F α) → F (F α) → K₀ F α` and `D (H) (α) | mk : ListP (D H α) → K₀ H α → D H α`), so no syntactic path order proves termination. What does work is the reducibility argument, and it reduces the problem to a measure:
- *Children.* For a closed application `K p̄` of an inductive type former: the states that are subterms of `θ[p̄]`, for `θ` a subterm of an exposed field of `K`'s template that mentions no member or auxiliary of `K`'s block, and the states inside the `p_i`. Every unbacked edge of the model's graph is one of these (N4, N5′, N8, `Mask`; the kernel's discovery is syntactic, so a straddle makes a state only when the parameter is literally a partial application of an inductive type former).
- *`Good t`*, by recursion on a measure `μ`: for a type former applied to fewer arguments than its parameters, every state inside `t` is accessible under the child relation, and `Good a → Good (t a)` for every closed `a`; for any other closed term, every state inside it is accessible.
- *Every closed term is `Good`*, by induction on declaration order for the type formers and on the term; the application of a parameter is the case `Good (p_F)` applied to `Good` arguments. No conversion, λ or recursor case arises.
- *What is missing.* A well-founded `μ` on closed type-former terms with `μ a < μ t` and `μ (t a) ≤ μ t` (then `μ` with the remaining arity, lexicographically). The von Neumann rank of the value in metalean's set model is not one. The model encodes a function as the set of pairs `(x, y)` with `y` an element of the value at `x` (`M/SetTheory/ZFC/Aczel.lean:21-27`), so an argument at which the value is empty leaves no trace (`EmptyF (α : Type) : Type` with no constructor denotes `∅`, of rank 0, below its argument `Nat`), and the rank of a value can equal the rank of the function at a limit. The rank of the kind's denotation fails too: it collapses to `{∅}` when a later domain is empty (`Unit → Type` has the rank of `Type`; a parameter of type `Eq x Empty` empties the tail). The only link between a container's declared parameter kind and its argument's own telescope is the denotation of that kind, and that is where it collapses.
- *What would supply option (b) later.* Either a type-directed Kuratowski set model in which a function type into a non-proposition is a set of functions in the ordinary sense, propositions staying proof-irrelevant, sound for conversion and universe polymorphism (rebuilding `M/SetSemantics`); or a normalization theorem for the kinds of type formers (every closed kind has a well-founded tree of domains). Either one would replace N7b + N8 and allow removing R1–R4 from the kernel without changing `block_supported`'s statement.

### 0.4 Required `Metalean` relaxation for `Node::Proj` (`NestedCtorValid` and `StateEqNoRec`)

Bringing N4 and N5 to full depth uncovered a concrete 5-line Lean 4 / `leap-kernel`-accepted counterexample (found by Astra, independently confirmed by Fable) showing that syntactic `=` in `NestedCtorValid.{targetNoHere, recTeleNoHere, recIdxNoHere}` (`M/Typing/NestedSupported.lean:327-341`; *read*) and syntactic `NestedState` equality in `NestedRecTargetMatches` (`:304-313`) / `NestedZeroGraph` (`:644-677`) is strictly too strong for `leap-kernel`:

```lean
structure S (β : Type) where val : Nat

inductive C (F : Type → Type) (α : Type) (p : S (F α)) : Nat → Type
| mk : C F α p (p.val)

inductive T : Type
| intro : C (fun _ => Nat) T (S.mk Nat 0) 0 → T
```

- In `C`, `p : S (F α)` where `F` and `α` are free variables (`F α` is neutral normal form), so every valid Metalean reading of `Node::Proj S 0 p` (`S.rec [F α] … p`) must contain `var 1` (`α`) free in `S.rec`'s parameter slot.
- `leap-kernel` accepts `T`: `replace` allocates `_nested_C_0` for `C (fun _ => Nat) T (S.mk Nat 0)`, `_nested_C_0.mk` has return type `_nested_C_0 ((S.mk Nat 0).val)`, and `ind_app` (`inductive.rs:398-427`; *read*) tests `has_occ` on the kernel's `Node::Proj` AST (which has no parameter slot), so `(S.mk Nat 0).val` is clean.
- Yet `st.substParams (C.mk.targetIndices 0)` syntactically contains `S.rec [(fun _ => Nat) T] … (S.mk Nat 0)` (`.ind .here 0` occurs in it), falsifying `∃ ti₀, st.substParams … = ti₀.map (.step .refl)`. The same `Node::Proj` mechanism falsifies syntactic `=` in `recTeleNoHere` (`Fin p.val → C F α p`), `recIdxNoHere` (`C F α p p.val → C F α p 0`), and `NestedRecTargetMatches` / `N8(b)` (nested container `C` with `K₁ (C F α p) p.val`, or two containers `C₁, C₂` instantiating the same `K₁ T ((S.mk Nat 0).val)` occurrence with different `F₁, F₂`, giving one registry entry whose `ofAux` cannot be syntactically equal to both `st₁.fam` and `st₂.fam`).

**Pure-`Metalean` fix (zero kernel change, zero premise; ~1,000–2,000 lines in `M/`):**
1. Define **`StateEqNoRec E₀ I st₁ st₂`** in `M/Typing/NestedSupported.lean` with shared `(sig, head, sort, levels)` so `Fin` indices require no casts:
   ```lean
   def StateEqNoRec (E₀ : Env ζ₀) (I : Inductive ζ₀ ι) (st₁ st₂ : NestedState E₀ I) : Prop :=
     ∃ ps, st₁ = ⟨st₂.sig, st₂.head, st₂.sort, st₂.levels, ps⟩ ∧
       ∀ q, DefeqNoRec E₀ I (I.params.map (.step .refl)) (ps q) (st₂.params q)
         (((E₀.snoc (.inductive I)).get (.there st₂.head)).block.paramType st₂.levels st₂.params q)
   ```
   together with `StateEqNoRec.{of_eq, symm, trans, fam}` and `defeqNoRec_subst_congr` / `typeEqNoRec_subst_congr` (substituting `DefeqNoRec`-equal parameters into a well-typed predecessor expression/type gives `DefeqNoRec`/`TypeEqNoRec`-equal results; used in §5 N7b). (`NestedStateValid₀.of_stateEqNoRec` is not needed: consumer sites index `hvalid k` directly via `StateEqNoRec.nctors_eq`, and N3 proves `NestedStateValid₀` directly at each chosen class representative `ofAux I a_k`.)
2. Relax `NestedCtorValid.{targetNoHere, recTeleNoHere, recIdxNoHere}` unconditionally from syntactic `=` to `DefeqNoRec` / `TypeEqNoRec` in the ordinary / recursive-prefix context (`targetNoHere` and `recIdxNoHere` with existential type `∃ ti₀ T, DefeqNoRec ...` / `∃ r₀ T, DefeqNoRec ...`, matching `ordNonChild`, `:319-324`; `recTeleNoHere` keeping its `avoidsVar` conjunct), and relax `NestedRecTargetMatches`, `NestedZeroGraph.{injective, rank}` (uniformly on **both** `.inl s₁` and `.inr a₁` container-family clauses), `NestedOrdEdgeBacked`, `NestedRecEdgeBacked`, `NestedIhChild`, and `haux` from `=` to `StateEqNoRec`. Keep `NestedSupported₀` free of `EnvWF E₀` via `StateEqNoRec.nctors_eq` cast-based indexing of `hvalid k` in `NestedZeroGraph.rank` and `NestedIhChild`. Only primary `NestedSupported₀.recIdxNoHere` (`:685-688`, for `I`'s own primary constructors) stays exact `=`. Move the three pure-`Metalean` lemmas `levelRel_of_eval_eq`, `levelOk_of_eval_eq`, and `nestedSupported₀_of_positive_states` (restated for the relaxed form) from `L/Check/NestedSetSupported.lean` into `M/Typing/NestedSupported.lean`.
3. Update `M/SetSemantics/Consistency/NestedInductive.lean` (4 `choose_spec`/`obtain` rewrite sites `:1005, 1019, 1046, 2120`, `SemTele.mem_pi_of_proj_eq_reachable`, and reachable-prefix restructuring of `hrecTeleProj`/`hrecReachIff` at `:2113-2160`), `NestedZero.lean` (14 `NoHere` rewrite sites, `InstOf_eq_of_stateEqNoRec`, and the `hSk ▸` / `haux ▸` data-transport sites), and `NestedModel.lean` (1 `haux ▸` site). Both `NestedInductive.lean` and `NestedZero.lean` already have term-level `soundness_noRec` (`M/SetSemantics/Soundness/NoRec.lean:257`; *read*) alongside `typeEq_noRec_denote` (`:432`). Do **not** repair the unreachable Lean value kernel (`M/Checker/Value/NestedSound.lean` / `CheckSound.lean` / `RawSound.lean` / `Main.lean`): delete `verifyZeroRanks_sound` and follow the compiler upward through the broken value-kernel stream/nested-zero theorems (keeping `punitEnv`, `NoRecSound`, and general helpers untouched — moving `FamAxBridge.lean` into `SessionTheory` in §3.1 brings `M/Checker/Value/NoRecSound.lean` into the new route's imports, which imports only `NoRec`, `HeadType`, and `Metalean.Typing.*`, so the §0.4 reachability check covers `NoRecSound` as well), delete part 3 of `L/Check/NestedSetSupported.lean` (`nestedStateValid₀_of_famAx`, `nested_block_admit_and_setSupported`, replaced by 1c; parts 1–2 stay as M3 quarry), keep & update `L/Check/ConcreteWitnesses.lean` (proof body only, preserving the concrete `Tree` inhabitant of `NestedSupported₀`), and record the signed contract-inventory change in `audit/contracts/PENDING.md`.

**Why no new metatheory is needed to produce the `DefeqNoRec` conversions in N4, N5, and N8(b):** `exprDenotes_unique_defeq_gen` (`L/Nbe/Sound/SpinesAndCheckRules.lean:241-262`; *read*) is proved only for the full rule set `.all` (via `Defeq.uniqTy` and `Defeq.ind_inj`), not directly for `.noRec`. We do **not** apply it in `E₀.snoc (.inductive I)`! Instead, we apply it in the **public family-axiom world `axEnv E₀ I`** (IT 2), which is a full well-formed Metalean environment (`EnvWF (axEnv E₀ I)`) where `I`'s formers are axioms (no recursor for `I` exists!), so `.all` already applies and gives `axEnv E₀ I [Γ_fam] ⊢ lhs_fam ≡ rhs_fam : ty_fam`. Applying IT 3's already-proved **`famAxTarget_to_noRec`** (`L/Check/FamAxBridge.lean:1240-1246`; *read*, `axInst_sound`) to that derivation yields `DefeqNoRec E₀ I (substFamAxCtxM T.toFamMap Γ_fam) (primMap lhs_fam) (primMap rhs_fam) (primMap ty_fam)` in one step — zero new `.noRec` metatheory needed.

With this relaxation in `Metalean`, N4 and N5 are planned in [ctor-valid.md](stateful-layer-m1c/ctor-valid.md); section 5 is the index.

## 1. The interface: behind `Model.Inductive`

Milestone 1a (`6204f4b7d8`, [stateful-layer-m1a.md](stateful-layer-m1a.md) §6.1) encapsulates the inductive arm behind `Model.Inductive` with four declarations (`BlockRows`, `BlockCheckEv`, `extendBlock`, `extendBlock_rows`) over `Model.Pred`, `Model.BlockDecl`, `Model.Row`, `Model.Roles`, `Model.Reads`, `Model.RowsDenote`, and `Model.ReservedOK`, so replacing `Model/Inductive.lean` in milestone 1c requires zero edits to `Model/Step.lean`. **Note:** the Lean text in §1.1–1.3 below is the paper interface specification and has not been compiled.

| From 1a (`6204f4b7d8`) & `SessionTheory` | What 1c uses of it |
|---|---|
| `Term`, `ULevel`, `Row`, `IndDecl`, `BlockDecl` (`Model.Syntax`) | Abstract trees over structural names; rows (name, universe parameters, type, kind, flags); a submitted block (`params : Nat`, `types : List IndDecl`). |
| `Roles E pre`, `Reads E R ρ`, `ProjTeleOK` (`Model.Reads`) | Role map from row names to `RoleCoord` and inductive decorations; tree readings and projection certificates. |
| `RowsDenote E ρ rows`, `Pred` (`Model.Pred`) | Well-formed environment `E` over `pre : Env.Prefix punitEnv E` with `wf : EnvWF E`, `denotes : RowsDenote E ρ rows` (including `nodup`, `canonicalEq`, `reserved` with `quot`/`quotMk`, `propProj`, `axioms` with `Reads` witness), and `supported : ForallEnv SetSupported pre`. |
| `ReservedOK`, `IsGeneratedRecName`, `FreshName` (`Model.Reserved`, `Model.Syntax`) | Reserved-name shape validation, generated recursor name predicate, and freshness. |
| `cone`, `Renaming`, `RecStable`, `Hosts` (`Model.Host`, `Model.Step`) | Host-parametric `Checks`. |
| `SessionTheory.DiscoverRun` (6 transitive modules, 0 `Cells`/`Cut`/`Layered`) | `RawUniv`, `SessionHead`, `DExpr`, `ContainerAt`, `AuxKeyAt`, `AuxEntryAt`, `ReplaceBodyAt`, `ReplaceCtorsAt`, `ReplaceQueueAt` instantiated at `Hd := SessionHead`, `Pl := Name`. |
| `SessionTheory.Inductive.{Evidence,FamAx,Slots*,Stage*,Transfer,Tele*,Head*}` (~4,900 lines, 0 `Cells`/`Cut`/`Layered`) | Pure-`Metalean` typed evidence (`FormerEv`, `EntryEv`, `ExitEv`, `CtorEv`, `PubCtorEv`, `SupportTyped`) and inductive-block / slot / stage / transfer machinery. |

### 1.1 Safety switch, open trees (`OpenTerm`), `Registry`, `BlockSyn`, and renamings

`inductive.rs` sets `unsafe_ = inds[0].d.unsafe_` (`:794`, *read*) and rejects any former (`check_ind_metadata`, `:965-969`, *read*) or constructor (`check_ctor_params`, `:987`, *read*) whose safety flag disagrees. Both mixed-safety cases are refused by `BlockRows` below.

```lean
open Leap.SessionTheory (RawUniv SessionHead DExpr ContainerAt AuxKeyAt AuxEntryAt
  ReplaceBodyAt ReplaceCtorsAt ReplaceQueueAt sessionLitSupport)

def BlockDecl.isUnsafe (b : BlockDecl) : Bool :=
  b.types.any (·.unsafeFlag)

def BlockDecl.rename (ν : Renaming) (b : BlockDecl) : BlockDecl :=
  ⟨b.params, b.types.map (·.rename ν)⟩

/-- `Model/Host.lean:152-163` (`rfl` and `simp` over `IndDecl.rename`). -/
theorem Decl.rename_inductive (ν : Renaming) (b : BlockDecl) :
    (Decl.inductive b.params b.types).rename ν =
      .inductive (b.rename ν).params (b.rename ν).types := rfl

theorem BlockDecl.isUnsafe_rename (ν : Renaming) (b : BlockDecl) :
    (b.rename ν).isUnsafe = b.isUnsafe := by
  simp [BlockDecl.isUnsafe, BlockDecl.rename, IndDecl.rename]

/-- Structural injection `Model.ULevel → SessionTheory.RawUniv` (with inverse `ofRaw`). -/
def ULevel.toRaw : ULevel → RawUniv
  | .zero => .zero
  | .succ l => .succ l.toRaw
  | .max a b => .max a.toRaw b.toRaw
  | .imax a b => .imax a.toRaw b.toRaw
  | .param n => .param n

def ULevel.ofRaw : RawUniv → ULevel
  | .zero => .zero
  | .succ l => .succ (ofRaw l)
  | .max a b => .max (ofRaw a) (ofRaw b)
  | .imax a b => .imax (ofRaw a) (ofRaw b)
  | .param n => .param n

/-- Syntactic universe substitution used as the baseline before `LvlMapEq` in δ-exposure. -/
def ULevel.subst (ps : List Name) (us : List ULevel) : ULevel → ULevel
  | .zero => .zero
  | .succ l => .succ (l.subst ps us)
  | .max a b => .max (a.subst ps us) (b.subst ps us)
  | .imax a b => .imax (a.subst ps us) (b.subst ps us)
  | .param n => match ps.idxOf? n with
    | some i => us[i]?.getD (.param n)
    | none => .param n
```

To avoid the negative `priv_fresh` lookup (`priv a ∉ rows₀`) of `BlockSyntaxCore`, opened and expanded trees are parameterized over an abstract head type `Hd` (`OpenTermH Hd`), instantiated at `SessionHead` (`.name n` | `.priv a`) for discovery/walks (`OpenTerm`) and at `GenHead` (adding private constructors and recursors) for generation/restoration (§1.3). Private auxiliary heads are structurally disjoint from every host row name in every host `P`. The variable operations (`mapVars`, `shift`, `substOne`, `abstractOne`, `bindRaw`, `openPis`) are ported verbatim from `T/Inductive/Syntax.lean:77-118`.

```lean
/-- Open tree parameterized by its constant/projection head type `Hd`. -/
inductive OpenTermH (Hd : Type) where
  | bound (i : Nat)
  | free (id : Nat)
  | sort (l : ULevel)
  | const (hd : Hd) (us : List ULevel)
  | app (f a : OpenTermH Hd)
  | lam (dom body : OpenTermH Hd)
  | pi (dom body : OpenTermH Hd)
  | letE (ty val body : OpenTermH Hd)
  | proj (owner : Hd) (idx : Nat) (subject : OpenTermH Hd)
  | natLit (k : Nat)
  | strLit (s : String)
  deriving DecidableEq, Repr

abbrev OpenBinderH (Hd : Type) := Nat × OpenTermH Hd
abbrev OpenTerm := OpenTermH SessionHead
abbrev OpenBinderT := OpenBinderH SessionHead

def OpenTermH.mapHead {Hd₁ Hd₂ : Type} (f : Hd₁ → Hd₂) : OpenTermH Hd₁ → OpenTermH Hd₂
  | .bound i => .bound i
  | .free x => .free x
  | .sort l => .sort l
  | .const hd us => .const (f hd) us
  | .app fn a => .app (fn.mapHead f) (a.mapHead f)
  | .lam t b => .lam (t.mapHead f) (b.mapHead f)
  | .pi t b => .pi (t.mapHead f) (b.mapHead f)
  | .letE t v b => .letE (t.mapHead f) (v.mapHead f) (b.mapHead f)
  | .proj o i s => .proj (f o) i (s.mapHead f)
  | .natLit k => .natLit k
  | .strLit s => .strLit s

def Term.toOpen : Term → OpenTerm
  | .bound i => .bound i
  | .free i => .free i
  | .sort l => .sort l
  | .const n us => .const (.name n) us
  | .app f a => .app f.toOpen a.toOpen
  | .lam d b => .lam d.toOpen b.toOpen
  | .pi d b => .pi d.toOpen b.toOpen
  | .letE t v b => .letE t.toOpen v.toOpen b.toOpen
  | .proj o i s => .proj (.name o) i s.toOpen
  | .natLit k => .natLit k
  | .strLit s => .strLit s

def OpenTerm.toClosedDExpr : OpenTerm → Option (DExpr SessionHead)
  | .bound i => some (.bound i)
  | .free _ => none
  | .sort l => some (.sort l.toRaw)
  | .const hd us => some (.const hd (us.map ULevel.toRaw))
  | .app f a => return .app (← f.toClosedDExpr) (← a.toClosedDExpr)
  | .lam d b => return .lam (← d.toClosedDExpr) (← b.toClosedDExpr)
  | .pi d b => return .pi (← d.toClosedDExpr) (← b.toClosedDExpr)
  | .letE t v b => return .letE (← t.toClosedDExpr) (← v.toClosedDExpr) (← b.toClosedDExpr)
  | .proj o i s => return .proj o i (← s.toClosedDExpr)
  | .natLit k => some (.natLit k)
  | .strLit s => some (.strLit s)

def OpenTerm.ofDExpr : DExpr SessionHead → OpenTerm
  | .bound i => .bound i
  | .sort u => .sort (ULevel.ofRaw u)
  | .const hd us => .const hd (us.map ULevel.ofRaw)
  | .app f a => .app (ofDExpr f) (ofDExpr a)
  | .lam d b => .lam (ofDExpr d) (ofDExpr b)
  | .pi d b => .pi (ofDExpr d) (ofDExpr b)
  | .letE t v b => .letE (ofDExpr t) (ofDExpr v) (ofDExpr b)
  | .proj o i s => .proj o i (ofDExpr s)
  | .natLit k => .natLit k
  | .strLit s => .strLit s

section OpenTermOps
variable {Hd : Type}

def OpenTermH.spine : OpenTermH Hd → OpenTermH Hd × List (OpenTermH Hd)
  | .app f a => let (h, xs) := f.spine; (h, xs ++ [a])
  | e => (e, [])

def OpenTermH.apps (f : OpenTermH Hd) (xs : List (OpenTermH Hd)) : OpenTermH Hd :=
  xs.foldl .app f

def OpenTermH.vars (bs : List (OpenBinderH Hd)) : List (OpenTermH Hd) :=
  bs.map fun b => .free b.1

def OpenTermH.mapVars (onBound : Nat → Nat → OpenTermH Hd)
    (onFree : Nat → Nat → OpenTermH Hd) : Nat → OpenTermH Hd → OpenTermH Hd
  | d, .bound i => onBound d i
  | d, .free x => onFree d x
  | _, .sort l => .sort l
  | _, .const hd us => .const hd us
  | d, .app f a => .app (mapVars onBound onFree d f) (mapVars onBound onFree d a)
  | d, .lam t b => .lam (mapVars onBound onFree d t) (mapVars onBound onFree (d + 1) b)
  | d, .pi t b => .pi (mapVars onBound onFree d t) (mapVars onBound onFree (d + 1) b)
  | d, .letE t v b =>
      .letE (mapVars onBound onFree d t) (mapVars onBound onFree d v) (mapVars onBound onFree (d + 1) b)
  | d, .proj o i s => .proj o i (mapVars onBound onFree d s)
  | _, .natLit k => .natLit k
  | _, .strLit s => .strLit s

/-- Ported verbatim from `T/Inductive/Syntax.lean:94-114`. -/
def OpenTermH.shift (v : OpenTermH Hd) (n : Nat) : OpenTermH Hd :=
  v.mapVars (fun d i => .bound (if i < d then i else i + n)) (fun _ x => .free x) 0

def OpenTermH.substOne (body v : OpenTermH Hd) (depth : Nat) : OpenTermH Hd :=
  body.mapVars
    (fun d i => if i < d then .bound i else if i = d then v.shift d else .bound (i - 1))
    (fun _ x => .free x) depth

def OpenTermH.abstractOne (x : Nat) (body : OpenTermH Hd) : OpenTermH Hd :=
  body.mapVars (fun _ i => .bound i) (fun d j => if j = x then .bound d else .free j) 0

def OpenTermH.bindRaw (isLam : Bool) (xs : List (OpenBinderH Hd)) (body : OpenTermH Hd) :
    OpenTermH Hd :=
  xs.foldr (fun b e => (if isLam then .lam else .pi) b.2 (e.abstractOne b.1)) body

def OpenTermH.openPis : OpenTermH Hd → List (OpenTermH Hd) → Option (OpenTermH Hd)
  | t, [] => some t
  | .pi _ body, v :: vs => (body.substOne v 0).openPis vs
  | _, _ :: _ => none

def OpenTermH.substLevels (ps : List Name) (us : List ULevel) : OpenTermH Hd → OpenTermH Hd
  | .bound i => .bound i
  | .free x => .free x
  | .sort l => .sort (l.subst ps us)
  | .const hd ls => .const hd (ls.map (ULevel.subst ps us))
  | .app f a => .app (substLevels ps us f) (substLevels ps us a)
  | .lam t b => .lam (substLevels ps us t) (substLevels ps us b)
  | .pi t b => .pi (substLevels ps us t) (substLevels ps us b)
  | .letE t v b => .letE (substLevels ps us t) (substLevels ps us v) (substLevels ps us b)
  | .proj o i s => .proj o i (substLevels ps us s)
  | .natLit k => .natLit k
  | .strLit s => .strLit s

def OpenTermH.freeIn (x : Nat) : OpenTermH Hd → Bool
  | .free y => y == x
  | .app f a => f.freeIn x || a.freeIn x
  | .lam t b | .pi t b => t.freeIn x || b.freeIn x
  | .letE t v b => t.freeIn x || v.freeIn x || b.freeIn x
  | .proj _ _ s => s.freeIn x
  | _ => false

/-- Bound-variable closure at depth `d` on open trees: every `.bound i` under `d` enclosing
binders satisfies `i < d`. The pieces of an opened telescope satisfy `ClosedAt 0`. -/
def OpenTermH.ClosedAt : Nat → OpenTermH Hd → Prop
  | d, .bound i => i < d
  | _, .free _ | _, .sort _ | _, .const _ _ | _, .natLit _ | _, .strLit _ => True
  | d, .app f a => f.ClosedAt d ∧ a.ClosedAt d
  | d, .lam t b | d, .pi t b => t.ClosedAt d ∧ b.ClosedAt (d + 1)
  | d, .letE t v b => t.ClosedAt d ∧ v.ClosedAt d ∧ b.ClosedAt (d + 1)
  | d, .proj _ _ s => s.ClosedAt d

/-- Structural tree equality up to semantic `ULevel.eval` equality (`T/Inductive/Syntax.lean:171-185`,
needed because `subst_level` in `term.rs:506-510` / `verified_level_store.rs:56-76` simplifies
`max`/`imax` when rebuilding levels). -/
inductive OpenTermH.LvlMapEq : OpenTermH Hd → OpenTermH Hd → Prop where
  | bound {i} : LvlMapEq (.bound i) (.bound i)
  | free {x} : LvlMapEq (.free x) (.free x)
  | sort {l l'} : (∀ φ, l.eval φ = l'.eval φ) → LvlMapEq (.sort l) (.sort l')
  | const {hd ls ls'} : List.Forall₂ (fun l l' => ∀ φ, l.eval φ = l'.eval φ) ls ls' →
      LvlMapEq (.const hd ls) (.const hd ls')
  | app {f a f' a'} : LvlMapEq f f' → LvlMapEq a a' → LvlMapEq (.app f a) (.app f' a')
  | lam {t b t' b'} : LvlMapEq t t' → LvlMapEq b b' → LvlMapEq (.lam t b) (.lam t' b')
  | pi {t b t' b'} : LvlMapEq t t' → LvlMapEq b b' → LvlMapEq (.pi t b) (.pi t' b')
  | letE {t v b t' v' b'} : LvlMapEq t t' → LvlMapEq v v' → LvlMapEq b b' →
      LvlMapEq (.letE t v b) (.letE t' v' b')
  | proj {o i s s'} : LvlMapEq s s' → LvlMapEq (.proj o i s) (.proj o i s')
  | natLit {k} : LvlMapEq (.natLit k) (.natLit k)
  | strLit {s} : LvlMapEq (.strLit s) (.strLit s)

end OpenTermOps

def OpenTerm.mentions (active : List SessionHead) : OpenTerm → Bool
  | .const hd _ => active.contains hd
  | .proj o _ s => active.contains o || s.mentions active
  | .natLit _ => natLiteralNames.any fun n => active.contains (.name n)
  | .strLit _ => stringLiteralNames.any fun n => active.contains (.name n)
  | .app f a => f.mentions active || a.mentions active
  | .lam t b | .pi t b => t.mentions active || b.mentions active
  | .letE t v b => t.mentions active || v.mentions active || b.mentions active
  | _ => false

/-- One-step outer annotation gadget strip parameterized by the active unary/binary gadget names. -/
def OpenTerm.gadgetArg (unary binary : List Name) (e : OpenTerm) : Option OpenTerm :=
  match e.spine with
  | (.const (.name n) [_], [a]) => if unary.contains n then some a else none
  | (.const (.name n) [_], [a, _]) => if binary.contains n then some a else none
  | _ => none

inductive UnannotatesT (unary binary : List Name) : OpenTerm → OpenTerm → Prop where
  | done {x} : x.gadgetArg unary binary = none → UnannotatesT unary binary x x
  | strip {x y z} : x.gadgetArg unary binary = some y →
      UnannotatesT unary binary y z → UnannotatesT unary binary x z

/-- Recursive/ordinary field exit over `p` primary and `r` auxiliary members. -/
inductive FieldExitT (p r : Nat) where
  | ordinary
  | recursive (target : Fin p ⊕ Fin r) (indices : List OpenTerm)
  deriving DecidableEq, Repr

/-- The nested-discovery registry, reusing `SessionTheory.DiscoverRun` directly. -/
abbrev Registry := List (AuxEntryAt SessionHead Name)

abbrev memberCountT (b : BlockDecl) (reg : Registry) : Nat :=
  b.types.length + reg.length

abbrev ctorsOfT (outss : List (List (DExpr SessionHead))) (j : Nat) : Nat :=
  (outss[j]?.getD []).length

/-- Heads used inside `GenerateViewsT` before `RestoreViewsT` (§1.3) eliminates private heads. -/
inductive GenHead where
  | name (n : Name)
  | privFam (a : Nat)
  | privCtor (a c : Nat)
  | privRec (a : Nat)
  deriving DecidableEq, Repr

structure GenIHT (k nf : Nat) where
  field : Fin nf
  target : Fin k
  args : List (OpenBinderH GenHead)
  indices : List (OpenTermH GenHead)
  ihId : Nat

structure GenCtorT (k : Nat) where
  name : GenHead
  fields : List (OpenBinderH GenHead)
  resultIndices : List (OpenTermH GenHead)
  ihs : List (GenIHT k fields.length)
  minorId : Nat

structure GenSortT (k : Nat) where
  family : GenHead
  recName : GenHead
  indices : List (OpenBinderH GenHead)
  majorId : Nat
  motiveId : Nat
  ctors : List (GenCtorT k)

structure GeneratedMemberT where
  name : Name
  universes : List Name
  type : Term
  owner : Name
  nparams : Nat
  nindices : Nat
  nmotives : Nat
  nminors : Nat
  k : Bool
  rules : List Rule
  deriving DecidableEq, Repr

abbrev GeneratedPackageT := List GeneratedMemberT
```

The syntactic data of a safe block (no row lookups, keeping trunk's field names from `BlockSyntaxCore` and `BlockSyntax` at `T/Inductive/BlockSyntax.lean:38-87, 344-460`) is indexed by `b : BlockDecl` so both `BlockLayoutPos` and `BlockEv` see the opened trees and exits directly:

```lean
/-- Pure syntactic data of a checked safe inductive block (zero row lookups).
`containers` is a finite association list so `BlockSyn.rename` needs no inverse of `ν.f`. -/
structure BlockSyn (b : BlockDecl) : Type where
  universes : List Name
  onlyProp : Bool
  recUniverses : List Name
  elim : ULevel
  kFlag : Bool
  recursive : Bool
  reflexive : Bool
  resultLevel : ULevel
  indexLevels : List ULevel
  unaryGadgets : List Name
  binaryGadgets : List Name
  containers : List (Name × ContainerAt SessionHead Name)
  seeds : List (List (DExpr SessionHead))
  registry : Registry
  outss : List (List (DExpr SessionHead))
  arity : Nat → Nat
  former : Fin (memberCountT b registry) → OpenTerm
  pubRoot : (s : Fin b.types.length) → Fin (b.types[s]).ctors.length → Term
  expandedRoot : (j : Fin (memberCountT b registry)) → Fin (ctorsOfT outss j.val) → OpenTerm
  P : List OpenBinderT
  pubParams : (s : Fin b.types.length) → Fin (b.types[s]).ctors.length → List OpenBinderT
  pubFields : (s : Fin b.types.length) → Fin (b.types[s]).ctors.length → List OpenBinderT
  pubRet : (s : Fin b.types.length) → Fin (b.types[s]).ctors.length → OpenTerm
  ctorParams : (j : Fin (memberCountT b registry)) → Fin (ctorsOfT outss j.val) → List OpenBinderT
  fields : (j : Fin (memberCountT b registry)) → Fin (ctorsOfT outss j.val) → List OpenBinderT
  unannotated : (j : Fin (memberCountT b registry)) → Fin (ctorsOfT outss j.val) → List OpenTerm
  ret : (j : Fin (memberCountT b registry)) → Fin (ctorsOfT outss j.val) → OpenTerm
  exits : (j : Fin (memberCountT b registry)) → (c : Fin (ctorsOfT outss j.val)) →
    Fin (fields j c).length → FieldExitT b.types.length registry.length
  args : (j : Fin (memberCountT b registry)) → (c : Fin (ctorsOfT outss j.val)) →
    Fin (fields j c).length → List OpenBinderT
  tails : (j : Fin (memberCountT b registry)) → (c : Fin (ctorsOfT outss j.val)) →
    Fin (fields j c).length → OpenTerm
  genP : List (OpenBinderH GenHead)
  genSorts : Fin (memberCountT b registry) → GenSortT (memberCountT b registry)
  restored : GeneratedPackageT

def BlockSyn.containerFn {b : BlockDecl} (syn : BlockSyn b) :
    SessionHead → Option (ContainerAt SessionHead Name)
  | .name n => (syn.containers.find? (·.1 == n)).map Prod.snd
  | .priv _ => none
```

**Renaming (`BlockSyn.rename`).** Because `SessionHead.rename ν` fixes `.priv a`, `GenHead.rename ν` fixes `.privFam`/`.privCtor`/`.privRec`, `DExpr.rename ν` / `ContainerAt.rename ν` / `AuxEntryAt.rename ν` / `OpenTerm.rename ν` / `FieldExitT.rename ν` / `GenSortT.rename ν` / `GeneratedMemberT.rename ν` map only `.name n ↦ .name (ν.f n)` and preserve all list lengths and free-variable `Nat` ids, `BlockSyn.rename (ν : Renaming) (syn : BlockSyn b) : BlockSyn (b.rename ν)` is a total structural map (`(syn.rename ν).registry = syn.registry.rename ν`, `(syn.rename ν).containers = syn.containers.map fun (n, ci) => (ν.f n, ci.rename ν)`, `(syn.rename ν).unaryGadgets = syn.unaryGadgets.map ν.f`, `(syn.rename ν).binaryGadgets = syn.binaryGadgets.map ν.f`, with every `Fin` dimension equal by `List.length_map`).

### 1.2 Freshness (`BlockFresh`), positive layout (`BlockLayoutPos`), support checks, and `extendBlock`

To keep host-parametric `Checks` satisfiable at every host `P` (which may hold unrelated rows of the block's names), the syntactic layout splits into a **negative** freshness part (`BlockFresh`, living in `BlockRows` only) and a **strictly positive** host-transportable part (`BlockLayoutPos`, living in both `BlockRows` and `BlockCheckEv`):

```lean
/-- Negative / freshness conditions on `rows₀` and `flagged` (in `BlockRows` only, never in
`BlockCheckEv`). Non-anonymity sits here because `Renaming` fixes `fixedNames`, not `.anonymous`. -/
def BlockFresh (rows₀ : List Row) (flagged : List Name) (rs : List Row) : Prop :=
  (rs.map (·.name)).Nodup ∧
  ∀ r ∈ rs, r.name ≠ .anonymous ∧
    r.name ∉ rows₀.map (·.name) ∧
    r.name ∉ flagged ∧
    ¬ IsGeneratedRecName rows₀ r.name

/-- Bridge for M3 from the kernel's `taken` test (`inductive.rs:955`, *read*)
through `FreshName`: `not in allRows` implies not in `logical` and not in `flaggedNames`, and
`IsGeneratedRecName` is monotone in `rows`. -/
theorem blockFresh_of_freshName {before : List Entry} {rs : List Row}
    (hnd : (rs.map (·.name)).Nodup) (hfr : ∀ r ∈ rs, FreshName before r.name) :
    BlockFresh (logical before) (flaggedNames before) rs

/-- For an inductive former, constructor, or recursor row, `ReservedOK` is independent of `rows`
(`Model/Reserved.lean:150-170`: every arm mentioning `rows` requires `Kind.axiom`). -/
theorem reservedOK_inductive_rows_indep {rows₁ rows₂ : List Row} {r : Row}
    (hk : (∃ np ni cs rec refl nst all res idx, r.kind = .former np ni cs rec refl nst all res idx) ∨
          (∃ ind np nf, r.kind = .ctor ind np nf) ∨
          (∃ np ni nm nmin rules k ind, r.kind = .recursor np ni nm nmin rules k ind)) :
    ReservedOK rows₁ r ↔ ReservedOK rows₂ r
```

Every helper predicate inside `BlockLayoutPos` obeys two design invariants guaranteeing host transport: **(a)** every reference to `rows₀` is a **strictly positive** existential `∃ r ∈ rows₀, r.name = n ∧ …` (never "no row named `n`"); **(b)** every row looked up lies in `cone sp before (.inductive b.params b.types) rs` (`Model/Host.lean:71-96` at `6204f4b7d8`, *read*: `cone` closes under `Row.refs` and `indBlockSiblings`). Note in particular that `GadgetsOK` does not hardcode `` `outParam ``/`` `optParam `` (which are in `spelledNames`, not `fixedNames`, so `Renaming` may move them); `GadgetsOK` checks only the positive definition shape in `rows₀`, which transports directly under `ν.f`.

```lean
def Kind.isFormer : Kind → Bool
  | .former _ _ _ _ _ _ _ _ _ => true
  | _ => false

/-- All `.name n` constant heads occurring in a `DExpr SessionHead`. -/
def DExpr.constNames : DExpr SessionHead → List Name
  | .const (.name n) _ => [n]
  | .app f a => f.constNames ++ a.constNames
  | .lam t b | .pi t b => t.constNames ++ b.constNames
  | .letE t v b => t.constNames ++ v.constNames ++ b.constNames
  | .proj _ _ s => s.constNames
  | _ => []

/-- Strictly positive gadget-shape witness in `rows₀` (transportable even if `ν` renames
`outParam`/`semiOutParam`/`optParam`/`autoParam`, which are not in `fixedNames`). -/
def GadgetsOK (rows₀ : List Row) (unary binary : List Name) : Prop :=
  (∀ n ∈ unary, ∃ r ∈ rows₀, r.name = n ∧ r.unsafeFlag = false ∧ r.partialFlag = false ∧
    ∃ p h, r.params = [p] ∧ r.kind = .definition (.lam (.sort (.param p)) (.bound 0)) h) ∧
  (∀ n ∈ binary, ∃ r ∈ rows₀, r.name = n ∧ r.unsafeFlag = false ∧ r.partialFlag = false ∧
    ∃ p A h, r.params = [p] ∧ r.kind = .definition (.lam (.sort (.param p)) (.lam A (.bound 1))) h)

/-- Strictly positive container catalogue in `rows₀` for `ReplaceQueueAt`:
- every `(n, ci) ∈ containers` matches a safe former row, its sibling formers, and all their
  constructor rows in `rows₀` (all inside `cone` via `Row.refs` + `indBlockSiblings`);
- every non-primary `.const (.name n)` queried in `seeds` or any `ci.siblingCtors` that is
  absent from `containers` has a POSITIVE witness in `rows₀` that its kind is not `.former`. -/
def ContainerCatalogueT (rows₀ : List Row) (primaryNames : List Name)
    (containers : List (Name × ContainerAt SessionHead Name))
    (seeds : List (List (DExpr SessionHead))) : Prop :=
  (containers.map Prod.fst).Nodup ∧
  (∀ n ∈ primaryNames, n ∉ containers.map Prod.fst) ∧
  (∀ nc ∈ containers,
    let (n, ci) := nc
    ci.occ = n ∧ ci.siblingOccs.length = ci.nsorts ∧ ci.siblingCtors.length = ci.nsorts ∧
    ci.levelParams.length = ci.nlevels ∧ ci.sortIdx < ci.nsorts ∧
    ci.siblingOccs[ci.sortIdx]? = some n ∧
    (∃ r ∈ rows₀, r.name = n ∧ r.params = ci.levelParams ∧
      r.unsafeFlag = false ∧ r.partialFlag = false ∧
      ∃ ni cs rec refl nst res idx,
        r.kind = .former ci.nparams ni cs rec refl nst ci.siblingOccs res idx) ∧
    ∀ j : Fin ci.nsorts,
      let sibName := ci.siblingOccs[j.val]'(by omega)
      let ctTrees := ci.siblingCtors[j.val]'(by omega)
      ∃ rsib ∈ rows₀, rsib.name = sibName ∧ rsib.params = ci.levelParams ∧
        rsib.unsafeFlag = false ∧ rsib.partialFlag = false ∧
        ∃ ni cs rec refl nst res idx,
          rsib.kind = .former ci.nparams ni cs rec refl nst ci.siblingOccs res idx ∧
          cs.length = ctTrees.length ∧
          ∀ k : Fin cs.length,
            ∃ rc ∈ rows₀, rc.name = cs[k.val] ∧ rc.params = ci.levelParams ∧
              rc.unsafeFlag = false ∧ rc.partialFlag = false ∧
              ∃ nf, rc.kind = .ctor sibName ci.nparams nf ∧
                rc.type.toOpen.toClosedDExpr = some (ctTrees[k.val]'(by omega))) ∧
  let queried := (seeds.flatten ++ containers.flatMap fun (_, ci) => ci.siblingCtors.flatten).flatMap
    DExpr.constNames
  ∀ n ∈ queried, n ∉ primaryNames → n ∉ containers.map Prod.fst →
    ∃ r ∈ rows₀, r.name = n ∧ r.kind.isFormer = false

/-- One head-exposure step (β, ζ, or strictly positive δ at a safe total definition in `rows₀`,
matching `DeltaCopy` up to semantic level equality `LvlMapEq` because `subst_level` simplifies
`max`/`imax`). -/
def ExposeStepT (rows₀ : List Row) (x y : OpenTerm) : Prop :=
  (∃ A b v rest, x.spine = (.lam A b, v :: rest) ∧ y = (b.substOne v 0).apps rest) ∨
  (∃ A v b rest, x.spine = (.letE A v b, rest) ∧ y = (b.substOne v 0).apps rest) ∨
  (∃ n us rest r v h V', x.spine = (.const (.name n) us, rest) ∧
    r ∈ rows₀ ∧ r.name = n ∧ r.kind = .definition v h ∧
    r.unsafeFlag = false ∧ r.partialFlag = false ∧ us.length = r.params.length ∧
    OpenTermH.LvlMapEq (v.toOpen.substLevels r.params us) V' ∧
    y = V'.apps rest)

/-- Syntactic shapes that `Checker::is_whnf` (`check.rs:431-456`) recognizes without looking up a row. -/
def OpenTermH.isWhnfShape {Hd : Type} : OpenTermH Hd → Bool
  | .pi _ _ | .sort _ | .free _ | .bound _ | .lam _ _ | .natLit _ | .strLit _ => true
  | _ => false

/-- Built from `.pi`, `.sort` and variables alone. -/
def OpenTermH.Simple {Hd : Type} : OpenTermH Hd → Prop
  | .bound _ | .free _ | .sort _ => True
  | .pi d b => d.Simple ∧ b.Simple
  | _ => False

/-- Syntactic opening of a former type's telescope: a `Π` is peeled keeping any `Simple` domain
unchanged (non-simple domains may have gadgets stripped by `unannotated` or convert up to `defeq`,
certified by `FormerReadsT`); any non-WHNF-shape term may be replaced by its `Checker::whnf` reduct. -/
inductive FormerOpensT : OpenTerm → List OpenBinderT → OpenTerm → Prop where
  | done {x} : FormerOpensT x [] x
  | reduce {x y bs z} : x.isWhnfShape = false → FormerOpensT y bs z → FormerOpensT x bs z
  | peel {A A' B i bs z} : (A.Simple → A' = A) →
      FormerOpensT (B.substOne (.free i) 0) bs z →
      FormerOpensT (.pi A B) ((i, A') :: bs) z

/-- Field walk from a written field domain to its ordinary or recursive exit.
Note: deliberately omits the trunk's `¬ (Avoid x ∧ Indep x)` guard and tests `Avoid`/`Indep` on
the unannotated domain `A'` rather than `A`; both are weakenings implied by the kernel's walk and
suffice for `block_wf`/`block_supported`. -/
inductive FieldWalkT (rows₀ : List Row) (Avoid Indep : OpenTerm → Prop)
    (unary binary : List Name) : OpenTerm → List OpenBinderT → OpenTerm → Prop where
  | done {x} : FieldWalkT rows₀ Avoid Indep unary binary x [] x
  | expose {x y bs z} : ExposeStepT rows₀ x y →
      FieldWalkT rows₀ Avoid Indep unary binary y bs z →
      FieldWalkT rows₀ Avoid Indep unary binary x bs z
  | peel {A A' B i bs z} : UnannotatesT unary binary A A' →
      Avoid A' → Indep A' →
      FieldWalkT rows₀ Avoid Indep unary binary (B.substOne (.free i) 0) bs z →
      FieldWalkT rows₀ Avoid Indep unary binary (.pi A B) ((i, A') :: bs) z

/-- All free locals occurring in `e` lie in `xs`. -/
def ScopedT (xs : List Nat) : OpenTerm → Prop
  | .free y => y ∈ xs
  | .app f a => ScopedT xs f ∧ ScopedT xs a
  | .lam t b | .pi t b => ScopedT xs t ∧ ScopedT xs b
  | .letE t v b => ScopedT xs t ∧ ScopedT xs v ∧ ScopedT xs b
  | .proj _ _ s => ScopedT xs s
  | _ => True

def BinderScopeT (xs : List Nat) : List OpenBinderT → Prop
  | [] => True
  | (i, dom) :: bs => ScopedT xs dom ∧ BinderScopeT (xs ++ [i]) bs

def memberHeadT (b : BlockDecl) (reg : Registry) (t : Nat) : Option SessionHead :=
  if ht : t < b.types.length then some (.name (b.types[t]).sig.name)
  else if t - b.types.length < reg.length then some (.priv (t - b.types.length))
  else none

def ExitAtT (b : BlockDecl) (reg : Registry) (levels : List ULevel) (P : List OpenBinderT)
    (arity : Nat → Nat) (Clean : OpenTerm → Prop) :
    FieldExitT b.types.length reg.length → OpenTerm → Prop
  | .ordinary, z => Clean z
  | .recursive t indices, z =>
      let tn := match t with | .inl s => s.val | .inr a => b.types.length + a.val
      ∃ hd, memberHeadT b reg tn = some hd ∧
        z.spine = (.const hd levels, OpenTermH.vars P ++ indices) ∧
        indices.length = arity tn ∧ ∀ i ∈ indices, Clean i

def recIdsBeforeT {p r : Nat} (fields : List OpenBinderT) (exits : Fin fields.length → FieldExitT p r)
    (g : Nat) : List Nat :=
  (List.finRange fields.length).filterMap fun i =>
    if i.val < g then
      match exits i with
      | .recursive _ _ => some (fields[i]).1
      | .ordinary => none
    else none

def OpenedCtorT (unary binary : List Name) (root : OpenTerm) (P params : List OpenBinderT)
    (fields : List OpenBinderT) (unannotated : List OpenTerm) (ret : OpenTerm) : Prop :=
  params.map Prod.fst = P.map Prod.fst ∧
  root = OpenTermH.bindRaw false params (OpenTermH.bindRaw false fields ret) ∧
  unannotated.length = fields.length ∧
  (∀ (g : Fin fields.length) (hu : g.val < unannotated.length),
    UnannotatesT unary binary (fields[g]).2 unannotated[g.val]) ∧
  (P.map Prod.fst ++ fields.map Prod.fst).Nodup ∧
  (∀ p ∈ params, p.2.ClosedAt 0) ∧ (∀ f ∈ fields, f.2.ClosedAt 0) ∧ ret.ClosedAt 0

def FieldWalkAtT (rows₀ : List Row) (unary binary : List Name) (b : BlockDecl) (reg : Registry)
    (levels : List ULevel) (P : List OpenBinderT) (arity : Nat → Nat)
    (earlier recIds : List Nat) (dom : OpenTerm) (args : List OpenBinderT)
    (z : OpenTerm) (exit : FieldExitT b.types.length reg.length) : Prop :=
  let active : List SessionHead :=
    (b.types.map fun t => SessionHead.name t.sig.name) ++
    List.ofFn (fun a : Fin reg.length => SessionHead.priv a.val)
  let Avoid := fun x : OpenTerm => x.mentions active = false
  let Indep := fun x : OpenTerm => ∀ y ∈ recIds, x.freeIn y = false
  FieldWalkT rows₀ Avoid Indep unary binary dom args z ∧
  ExitAtT b reg levels P arity (fun x => Avoid x ∧ Indep x) exit z ∧
  (P.map Prod.fst ++ earlier ++ args.map Prod.fst).Nodup ∧
  BinderScopeT (P.map Prod.fst ++ earlier) args
```

The three syntactic support checks in `BlockLayoutPos` (§2, §5 N2/N7a/N7b/N8) are likewise strictly positive in `rows₀`:

```lean
/-- 1. Uniform occurrences (`inductive.rs:337-397`, N2): below the `np` parameter binders of every
original constructor type, every occurrence of a primary family name is applied to the block's
universe parameters and to the `np` parameter bound variables at the current binder depth `d`
(handles `np = 0` via `occ` with `args = []`, and `> np` arguments by `app` peeling trailing
arguments down to the `np`-arg `occ` prefix). -/
def Term.apps (f : Term) (xs : List Term) : Term := xs.foldl .app f

inductive Term.UniformOccs (primaryNames : List Name) (ps : List Name) (np : Nat) :
    Nat → Term → Prop where
  | occ {d n} : n ∈ primaryNames →
      UniformOccs primaryNames ps np d
        (Term.apps (.const n (ps.map ULevel.param))
          (List.ofFn fun q : Fin np => Term.bound (d + (np - 1 - q.val))))
  | const {d n us} : n ∉ primaryNames → UniformOccs primaryNames ps np d (.const n us)
  | app {d f a} : UniformOccs primaryNames ps np d f → UniformOccs primaryNames ps np d a →
      UniformOccs primaryNames ps np d (.app f a)
  | lam {d t b} : UniformOccs primaryNames ps np d t → UniformOccs primaryNames ps np (d + 1) b →
      UniformOccs primaryNames ps np d (.lam t b)
  | pi {d t b} : UniformOccs primaryNames ps np d t → UniformOccs primaryNames ps np (d + 1) b →
      UniformOccs primaryNames ps np d (.pi t b)
  | letE {d t v b} : UniformOccs primaryNames ps np d t → UniformOccs primaryNames ps np d v →
      UniformOccs primaryNames ps np (d + 1) b → UniformOccs primaryNames ps np d (.letE t v b)
  | proj {d o i s} : o ∉ primaryNames → UniformOccs primaryNames ps np d s →
      UniformOccs primaryNames ps np d (.proj o i s)
  | bound {d i} : UniformOccs primaryNames ps np d (.bound i)
  | free {d x} : UniformOccs primaryNames ps np d (.free x)
  | sort {d l} : UniformOccs primaryNames ps np d (.sort l)
  | natLit {d k} : (∀ n ∈ natLiteralNames, n ∉ primaryNames) →
      UniformOccs primaryNames ps np d (.natLit k)
  | strLit {d s} : (∀ n ∈ stringLiteralNames, n ∉ primaryNames) →
      UniformOccs primaryNames ps np d (.strLit s)

def UniformOccsOK (b : BlockDecl) (syn : BlockSyn b) : Prop :=
  let primaryNames := b.types.map (·.sig.name)
  ∀ (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length),
    ∃ body : Term, ((b.types[s]).ctors[c]).sig.type.toOpen.toClosedDExpr.bind (·.peelPis b.params) =
        body.toOpen.toClosedDExpr ∧
      body.UniformOccs primaryNames syn.universes b.params 0

/-- Partition of `reg` into contiguous allocation groups (each group shares one container block's
sibling formers, levels, and abstracted parameters, and carries a positive former lookup in `rows₀`
giving its container's `nested` count and sibling list `all`). -/
structure GroupPartition (rows₀ : List Row) (reg : Registry) where
  ngroups : Nat
  groupOf : Fin reg.length → Fin ngroups
  groupNested : Fin ngroups → Nat
  groupSibs : Fin ngroups → List Name
  groupLevels : Fin ngroups → List RawUniv
  groupParams : Fin ngroups → List (DExpr SessionHead)
  entriesOK : ∀ a : Fin reg.length,
    let g := groupOf a
    ∃ r ∈ rows₀, r.name = reg[a].key.containerOcc ∧ r.unsafeFlag = false ∧ r.partialFlag = false ∧
      ∃ np ni cs rec refl res idx,
        r.kind = .former np ni cs rec refl (groupNested g) (groupSibs g) res idx ∧
        reg[a].key.rawLevels = groupLevels g ∧
        reg[a].key.abstractedParams = groupParams g

/-- Auxiliary `a'` occurs anywhere in the expanded constructors of entry `a`. -/
def MentionsPriv (outss : List (List (DExpr SessionHead))) (p a a' : Nat) : Prop :=
  ∃ ct ∈ outss[p + a]?.getD [], ct.Mentions (fun hd => hd = .priv a') (fun _ _ => False)

/-- 2. Existing `group_order` + `has_own_prefix = false` (`inductive.rs:2465-2482, 2669-2766`, N7a):
for ordinary-container groups (`groupNested g = 0`), no parameter applies a member of the
container's own sibling block to a strict structural prefix of `groupParams g`
(`has_own_prefix = false`), and there is a strict topological order `pos` over ordinary-container
groups respecting inter-group `.priv` mentions. -/
def GroupOrderOK (rows₀ : List Row) (b : BlockDecl) (syn : BlockSyn b) : Prop :=
  ∃ (gp : GroupPartition rows₀ syn.registry) (pos : Fin gp.ngroups → Nat),
    (∀ g : Fin gp.ngroups, gp.groupNested g = 0 →
      ∀ param ∈ gp.groupParams g,
        match param.spine with
        | (.const (.name sib) _, pfx) =>
            sib ∈ gp.groupSibs g → pfx.length < (gp.groupParams g).length →
            pfx ≠ (gp.groupParams g).take pfx.length
        | _ => True) ∧
    (∀ (a₁ a₂ : Fin syn.registry.length),
      gp.groupNested (gp.groupOf a₁) = 0 → gp.groupNested (gp.groupOf a₂) = 0 →
      gp.groupOf a₁ ≠ gp.groupOf a₂ →
      MentionsPriv syn.outss b.types.length a₁.val a₂.val →
      pos (gp.groupOf a₂) < pos (gp.groupOf a₁))

/-- Peel leading Π binders syntactically and take the head constant of the spine (R3). -/
def DExpr.peeledHead : DExpr SessionHead → Option SessionHead
  | .pi _ b => b.peeledHead
  | e => match e.spine.1 with
    | .const hd _ => some hd
    | _ => none

/-- 3. Confined zero check R1–R4 (§0.3, N7b, N8): vacuous unless the block is nested, its result
level can vanish at some valuation (`∃ φ, syn.resultLevel.eval φ = 0`, matching `NestedSupported₀`
and implying the kernel's `definitely_positive` failed), and at least one registry container is
itself nested. When triggered, every group `g` has a template discovery run (R1, excluding its own
container block's members as containers), every template auxiliary instantiates to an entry of
`syn.registry` (R2, forming `g`'s family), and a global rank `pos : Fin gp.ngroups → Nat` strictly
decreases on every mention of `.priv a'` in any family member's expanded constructor field other
than the single R3-matched peeled head (including no self-edge `g' = g`, R4). -/
def ZeroCheckNestedOK (rows₀ : List Row) (b : BlockDecl) (syn : BlockSyn b) : Prop :=
  ∃ (gp : GroupPartition rows₀ syn.registry) (pos : Fin gp.ngroups → Nat),
    (syn.registry ≠ [] ∧ (∃ φ, syn.resultLevel.eval φ = 0) ∧ ∃ g, gp.groupNested g > 0) →
    ∀ g : Fin gp.ngroups,
      -- R1: container block's template run (stored ctors if `groupNested g = 0`, else `ReplaceQueueAt`
      -- on its stored ctors with its own sibling names excluded from the container map)
      ∃ (tContainers : List (Name × ContainerAt SessionHead Name))
        (tSeeds tOutss : List (List (DExpr SessionHead)))
        (tReg : Registry) (tParams : Nat) (tLevels : List Name),
        ContainerCatalogueT rows₀ (gp.groupSibs g) tContainers tSeeds ∧
        (if gp.groupNested g = 0 then tReg = [] ∧ tOutss = tSeeds
         else ReplaceQueueAt
           (fun | .name n => (tContainers.find? (·.1 == n)).map Prod.snd | .priv _ => none)
           ((gp.groupSibs g).map .name) SessionHead.priv sessionLitSupport
           tParams (tLevels.map .param) [] tSeeds tOutss tReg) ∧
        -- R2: each template auxiliary instantiates to an entry `famAux τ` of `syn.registry`
        ∃ (famAux : Fin tReg.length → Fin syn.registry.length),
          (∀ τ : Fin tReg.length,
            let tk := tReg[τ].key
            let ek := syn.registry[famAux τ].key
            ek.containerOcc = tk.containerOcc ∧ ek.containerSort = tk.containerSort ∧
            (∃ ls', tk.rawLevels.mapM (fun u => (DExpr.univCopy tLevels (gp.groupLevels g) u).map (·.1)) = some ls' ∧
              ek.rawLevels = ls') ∧
            (∃ ps', tk.abstractedParams.mapM (fun p =>
                (DExpr.copyLevels tLevels (gp.groupLevels g) p).map (DExpr.instTerms (gp.groupParams g) 0)) = some ps' ∧
              ek.abstractedParams = ps')) ∧
          -- R3 & R4: for every family member (own group member or `famAux τ`), every constructor field:
          -- every `.priv a'` occurrence other than an R3-matched peeled head forces `pos (groupOf a') < pos g`.
          ∀ (mem : Fin (gp.groupSibs g).length ⊕ Fin tReg.length)
            (e : Fin syn.registry.length),
            (match mem with
             | .inl s => gp.groupOf e = g ∧ syn.registry[e].key.containerSort = s.val
             | .inr τ => e = famAux τ) →
            let tIdx := match mem with | .inl s => s.val | .inr τ => (gp.groupSibs g).length + τ.val
            ∀ (c : Nat) (tCt bCt : DExpr SessionHead),
              (tOutss[tIdx]?.bind (·[c]?)) = some tCt →
              (syn.outss[b.types.length + e.val]?.bind (·[c]?)) = some bCt →
              ∀ (k : Nat) (tDom bDom : DExpr SessionHead),
                tCt.piDomainAt k = some tDom → bCt.piDomainAt k = some bDom →
                let matchedHead : Option SessionHead :=
                  match tDom.peeledHead, bDom.peeledHead with
                  | some (.name sib), some (.priv a') =>
                      if ∃ (ha' : a' < syn.registry.length),
                          gp.groupOf ⟨a', ha'⟩ = g ∧
                          (gp.groupSibs g)[(syn.registry[a']).key.containerSort]? = some sib
                      then some (.priv a') else none
                  | some (.priv τ), some (.priv a') =>
                      if ∃ hτ : τ < tReg.length, (famAux ⟨τ, hτ⟩).val = a'
                      then some (.priv a') else none
                  | _, _ => none
                -- Every `.priv a'` occurring in `bDom` outside that single matched peeled head satisfies `pos < pos g`:
                ∀ a' : Fin syn.registry.length,
                  bDom.MentionsOutsidePeeledHead matchedHead (.priv a'.val) →
                  pos (gp.groupOf a') < pos g
```

The trigger reads the containers' nested counts from `gp`, whose `entriesOK` finds each registry entry's former row in `rows₀`, and not from a lookup of its own: `rows₀` then occurs only positively, which the transport to a host needs (`blockLayoutPos_rows_rename` has no hypothesis that the host's row names are distinct, and a second row of a container's name with `nst > 0` would otherwise fire the trigger there). Where the names of `rows₀` are distinct the count `gp` reads is the row's, so the clause is the kernel's test (`check_zero_rank`, `inductive.rs:2488-2507`, which looks each group's container up in the declarations); `block_supported` has that from `P.denotes` and milestone 3's witness from `Inv`. The equivalence with the form that looks the row up directly is a lemma next to the definition (`zeroCheckNestedOK_iff_trig`), under `(rows₀.map (·.name)).Nodup` and given a partition of the registry, which `GroupOrderOK` provides in a layout.

(In the transcription, `DExpr.MentionsOutsidePeeledHead` peels the leading Πs, checks all Π domains and all spine arguments of the peeled target, and checks the peeled head itself unless it equals `matchedHead` — matching R3's "the domains of the peeled products and the arguments of the head are still searched for other auxiliaries".)

Putting the clauses together gives `BlockLayoutPos`, `BlockUnsafeLayout`, and `BlockRows`:

```lean
def totalCtorsT (b : BlockDecl) : Nat :=
  b.types.foldl (fun acc t => acc + t.ctors.length) 0

/-- Strictly positive syntactic layout of a safe inductive block, parameterized by `syn : BlockSyn b`.
`GenRestoreOK` (generation, restoration, and installed recursor tail) is defined in §1.3. -/
def BlockLayoutPos (rows₀ : List Row) (b : BlockDecl) (syn : BlockSyn b) (rs : List Row) : Prop :=
  -- 1. Safe header, universe parameters, elimination / kFlag / recursive flags
  b.types ≠ [] ∧
  (∀ i ∈ b.types, i.unsafeFlag = false ∧ i.sig.params = syn.universes ∧
    ∀ c ∈ i.ctors, c.unsafeFlag = false ∧ c.sig.params = syn.universes) ∧
  syn.universes.Nodup ∧
  (if syn.onlyProp then syn.recUniverses = syn.universes ∧ syn.elim = .zero
   else ∃ u, syn.recUniverses = u :: syn.universes ∧ u ∉ syn.universes ∧ syn.elim = .param u) ∧
  syn.indexLevels.length = b.types.length ∧
  (syn.recursive = false → syn.registry = [] ∧ ∀ j c g, syn.exits j c g = .ordinary) ∧
  (syn.kFlag = true ↔ memberCountT b syn.registry = 1 ∧
    (∀ φ, syn.resultLevel.eval φ = 0) ∧
    ∃ j c, ctorsOfT syn.outss j.val = 1 ∧ syn.fields j c = []) ∧
  -- 2. Installed former & constructor rows (recursor tail checked by `GenRestoreOK` in §1.3)
  (rs.map (·.name)).Nodup ∧
  (∀ r ∈ rs, r.unsafeFlag = false ∧ r.partialFlag = false) ∧
  rs.length = b.types.length + totalCtorsT b + memberCountT b syn.registry ∧
  (∀ s : Fin b.types.length,
    ∃ r, rs[s.val]? = some r ∧ SigEq (b.types[s]).sig r ∧
      ∃ idxL, syn.indexLevels[s.val]? = some idxL ∧
      r.kind = .former b.params (b.types[s]).indices ((b.types[s]).ctors.map (·.sig.name))
        syn.recursive syn.reflexive syn.registry.length (b.types.map (·.sig.name))
        syn.resultLevel idxL) ∧
  (List.Forall₂ (fun (ic : IndDecl × CtorDecl) (r : Row) =>
      SigEq ic.2.sig r ∧ r.kind = .ctor ic.1.sig.name b.params ic.2.fields)
    (b.types.flatMap fun i => i.ctors.map (i, ·))
    ((rs.drop b.types.length).take (totalCtorsT b))) ∧
  -- 3. Positive gadget shapes & nested discovery (`SessionTheory.DiscoverRun`)
  GadgetsOK rows₀ syn.unaryGadgets syn.binaryGadgets ∧
  ContainerCatalogueT rows₀ (b.types.map (·.sig.name)) syn.containers syn.seeds ∧
  List.Forall₂ (fun (i : IndDecl) (ss : List (DExpr SessionHead)) =>
    List.Forall₂ (fun (c : CtorDecl) (seed : DExpr SessionHead) =>
      c.sig.type.toOpen.toClosedDExpr.bind (·.peelPis b.params) = some seed)
      i.ctors ss) b.types syn.seeds ∧
  ReplaceQueueAt syn.containerFn ((b.types.map (·.sig.name)).map .name) SessionHead.priv
    sessionLitSupport b.params (syn.universes.map RawUniv.param) [] syn.seeds syn.outss syn.registry ∧
  syn.outss.length = memberCountT b syn.registry ∧
  -- 4. Member arities, formers, roots, opened constructors, field walks, and return spines
  (∀ s : Fin b.types.length,
    syn.arity s.val = (b.types[s]).indices ∧
    syn.former (Fin.castAdd syn.registry.length s) = (b.types[s]).sig.type.toOpen ∧
    (b.types[s]).sig.type.toOpen.ClosedAt 0) ∧
  (∀ a : Fin syn.registry.length,
    ∃ r ∈ rows₀, r.name = syn.registry[a].key.containerOcc ∧
      ∃ np ni cs rec refl nst all res idx,
        r.kind = .former np ni cs rec refl nst all res idx ∧
        syn.arity (b.types.length + a.val) = ni ∧
        ∃ (fDExpr rDExpr peeled copied : DExpr SessionHead),
          OpenTerm.toClosedDExpr (syn.former (Fin.natAdd b.types.length a)) = some fDExpr ∧
          OpenTerm.toClosedDExpr r.type.toOpen = some rDExpr ∧
          DExpr.peelPis np rDExpr = some peeled ∧
          DExpr.copyLevels r.params syn.registry[a].key.rawLevels peeled = some copied ∧
          DExpr.peelPis b.params fDExpr =
            some (DExpr.instTerms syn.registry[a].key.abstractedParams 0 copied)) ∧
  (∀ s c, syn.pubRoot s c = ((b.types[s]).ctors[c]).sig.type) ∧
  (∀ j c,
    (syn.registry = [] →
      ((b.types[j.val]?).bind (·.ctors[c.val]?)).map (·.sig.type.toOpen) =
        some (syn.expandedRoot j c)) ∧
    (syn.registry ≠ [] → ∃ r body,
      (syn.expandedRoot j c).toClosedDExpr = some r ∧
      r.peelPis b.params = some body ∧
      (syn.outss[j.val]?).bind (·[c.val]?) = some body)) ∧
  syn.P.length = b.params ∧ (syn.P.map Prod.fst).Nodup ∧
  (∀ s c, (syn.pubParams s c).map Prod.fst = syn.P.map Prod.fst ∧
    (syn.pubRoot s c).toOpen =
      OpenTermH.bindRaw false (syn.pubParams s c) (OpenTermH.bindRaw false (syn.pubFields s c) (syn.pubRet s c)) ∧
    ((b.types[s]).ctors[c]).fields = (syn.pubFields s c).length ∧
    (syn.P.map Prod.fst ++ (syn.pubFields s c).map Prod.fst).Nodup ∧
    (∀ p ∈ syn.pubParams s c, p.2.ClosedAt 0) ∧
    (∀ f ∈ syn.pubFields s c, f.2.ClosedAt 0) ∧
    (syn.pubRet s c).ClosedAt 0 ∧
    ∃ hd us, (syn.pubRet s c).spine.1 = .const hd us) ∧
  (∀ j c, OpenedCtorT syn.unaryGadgets syn.binaryGadgets (syn.expandedRoot j c)
    syn.P (syn.ctorParams j c) (syn.fields j c) (syn.unannotated j c) (syn.ret j c)) ∧
  (∀ j c g,
    FieldWalkAtT rows₀ syn.unaryGadgets syn.binaryGadgets b syn.registry
      (syn.universes.map ULevel.param) syn.P syn.arity
      (((syn.fields j c).take g.val).map Prod.fst)
      (recIdsBeforeT (syn.fields j c) (syn.exits j c) g.val)
      ((syn.fields j c)[g]).2 (syn.args j c g) (syn.tails j c g) (syn.exits j c g)) ∧
  (∀ j c,
    let active : List SessionHead :=
      (b.types.map fun t => SessionHead.name t.sig.name) ++
      List.ofFn (fun a : Fin syn.registry.length => SessionHead.priv a.val)
    ∃ hd idx, memberHeadT b syn.registry j.val = some hd ∧
      (syn.ret j c).spine = (.const hd (syn.universes.map ULevel.param), OpenTermH.vars syn.P ++ idx) ∧
      idx.length = syn.arity j.val ∧
      ∀ i ∈ idx, i.mentions active = false ∧
        ∀ y ∈ recIdsBeforeT (syn.fields j c) (syn.exits j c) (syn.fields j c).length,
          i.freeIn y = false) ∧
  -- 5. Generation, restoration, and installed recursor rows (§1.3)
  GenRestoreOK rows₀ b syn rs ∧
  -- 6. Support checks (§2, §5 N2/N7a/N7b/N8)
  UniformOccsOK b syn ∧
  GroupOrderOK rows₀ b syn ∧
  ZeroCheckNestedOK rows₀ b syn

/-- Row-list transport lemma for M6 (`rowsOf_rename`) and M3 (`Checks` via `blockLayoutPos_hosts`).
`syn.keep` drops gadgets/containers outside the cone before renaming by `ν`. -/
theorem blockLayoutPos_rows_rename {sp : List Name} {before : List Entry} {b : BlockDecl}
    {syn : BlockSyn b} {rs : List Row} {rows' : List Row} {ν : Renaming}
    (hpos : BlockLayoutPos (logical before) b syn rs)
    (hcone : ∀ r ∈ cone sp before (.inductive b.params b.types) rs, r.rename ν ∈ rows')
    (hrec : RecStable ν rs) :
    BlockLayoutPos rows' (b.rename ν)
      ((syn.keep fun n => (coneClosed sp before (.inductive b.params b.types) rs).contains n).rename ν)
      (rs.map (·.rename ν))

/-- Host-transport corollary for M3 (`Checks` on an inductive block) at `rows' := P.rows`. -/
theorem blockLayoutPos_hosts {sp : List Name} {before : List Entry} {b : BlockDecl}
    {syn : BlockSyn b} {rs : List Row}
    (hpos : BlockLayoutPos (logical before) b syn rs) :
    ∀ (P : Pred) (ν : Renaming),
      Hosts P ν (cone sp before (.inductive b.params b.types) rs) →
      RecStable ν rs →
      BlockLayoutPos P.rows (b.rename ν)
        ((syn.keep fun n => (coneClosed sp before (.inductive b.params b.types) rs).contains n).rename ν)
        (rs.map (·.rename ν))

/-- Unsafe block layout (zero lookups into `rows₀`, since unsafe blocks may nest through unsafe
containers absent from `logical before`; agrees with `Identical` at `Model/Syntax.lean:227-238`). -/
def BlockUnsafeLayout (b : BlockDecl) (rs : List Row) : Prop :=
  ∃ (ps : List Name) (nst : Nat) (rec refl : Bool) (res : ULevel) (idxLs : List ULevel),
    b.types ≠ [] ∧ ps.Nodup ∧ idxLs.length = b.types.length ∧
    (∀ i ∈ b.types, i.unsafeFlag = true ∧ i.sig.params = ps ∧
      ∀ c ∈ i.ctors, c.unsafeFlag = true ∧ c.sig.params = ps) ∧
    (rs.map (·.name)).Nodup ∧
    (∀ r ∈ rs, r.unsafeFlag = true ∧ r.partialFlag = false) ∧
    rs.length = b.types.length + totalCtorsT b + (b.types.length + nst) ∧
    (∀ s : Fin b.types.length,
      ∃ r idxL, rs[s.val]? = some r ∧ idxLs[s.val]? = some idxL ∧ SigEq (b.types[s]).sig r ∧
        r.kind = .former b.params (b.types[s]).indices ((b.types[s]).ctors.map (·.sig.name))
          rec refl nst (b.types.map (·.sig.name)) res idxL) ∧
    (List.Forall₂ (fun (ic : IndDecl × CtorDecl) (r : Row) =>
        SigEq ic.2.sig r ∧ r.kind = .ctor ic.1.sig.name b.params ic.2.fields)
      (b.types.flatMap fun i => i.ctors.map (i, ·))
      ((rs.drop b.types.length).take (totalCtorsT b))) ∧
    (∀ s : Fin b.types.length,
      ∃ r, rs[b.types.length + totalCtorsT b + s.val]? = some r ∧
        r.name = .str (b.types[s]).sig.name "rec" ∧
        ∃ np ni nm nmin rules k, r.kind = .recursor np ni nm nmin rules k (b.types[s]).sig.name) ∧
    (∀ a : Fin nst,
      ∃ r b0, b.types[0]? = some b0 ∧
        rs[b.types.length + totalCtorsT b + b.types.length + a.val]? = some r ∧
        r.name = .str b0.sig.name s!"rec_{a.val + 1}" ∧
        ∃ np ni nm nmin rules k ind, r.kind = .recursor np ni nm nmin rules k ind)

/-- Full syntactic layout behind `Model.Step.RowsOf` for `.inductive` (matches `Model/Inductive.lean`). -/
def BlockRows (rows₀ : List Row) (flagged : List Name) (b : BlockDecl) (rs : List Row) : Prop :=
  BlockFresh rows₀ flagged rs ∧
  (∀ r ∈ rs, ReservedOK rows₀ r) ∧
  if b.isUnsafe then
    BlockUnsafeLayout b rs
  else
    ∃ syn : BlockSyn b, BlockLayoutPos rows₀ b syn rs
```

(For an unsafe block, `ReservedOK rows₀ r` rejects every reserved name because `r.unsafeFlag = true`; for a safe block, it enforces the canonical shapes of all 7 reserved inductives and 8 constructors and refuses the 4 reserved axioms and 4 quotient names.)

**Scope of primary former types.** Clause 4 of `BlockLayoutPos` requires each primary former type to be closed at depth zero. Every bound variable must have a binder in the type itself. The `SigEq` in clause 2 transfers this fact to the installed row. A later block can therefore specialize the row during nested discovery even when pending definitions prevent us from constructing a host for the dependency cone. Renaming changes heads and preserves binder depths, so `openTerm_rename_toOpen` and `openTermH_closedAt_mapHead` carry the proof through `blockLayoutPos_rows_rename`. The condition concerns only safe blocks.

**Where the public fields end.** In clause 4 the return term `syn.pubRet s c` has a constant at the head of its application spine. The constructor type therefore has exactly the products for `syn.pubParams s c` and `syn.pubFields s c`. Closure alone would let us count a field as part of the return term. For example, we could record zero fields for a constructor with one field by leaving its product in the return term. The condition on `syn.ret` concerns the expanded constructor. We need the condition on the public one when a later block specializes the installed type. Renaming maps the head to another constant by `openTermH_mapHead_spine`.

**What `Model.Inductive` exports about a block's rows.** `BlockRows` is a `public def` without `@[expose]`, so that replacing `Model/Inductive.lean` leaves `Model/Step.lean` untouched; a module that imports it cannot unfold it. The facts other modules need about the rows a block installs are therefore exported lemmas, stated here and proved in that file. `BlockFresh` is exposed (it speaks of lists only), and `Model/Inductive.lean` imports `Model.Host` for `cone` and `RecStable`.

```lean
theorem BlockRows.fresh {rows₀ : List Row} {flagged : List Name} {b : BlockDecl} {rs : List Row}
    (h : BlockRows rows₀ flagged b rs) : BlockFresh rows₀ flagged rs

theorem BlockRows.reservedOK {rows₀ : List Row} {flagged : List Name} {b : BlockDecl} {rs : List Row}
    (h : BlockRows rows₀ flagged b rs) : ∀ r ∈ rs, ReservedOK rows₀ r

theorem BlockRows.kinds {rows₀ : List Row} {flagged : List Name} {b : BlockDecl} {rs : List Row}
    (h : BlockRows rows₀ flagged b rs) :
    ∀ r ∈ rs,
      (∃ np ni cs rec refl nst all res idx, r.kind = .former np ni cs rec refl nst all res idx) ∨
      (∃ ind np nf, r.kind = .ctor ind np nf) ∨
      (∃ np ni nm nmin rules k ind, r.kind = .recursor np ni nm nmin rules k ind)

-- corollary of `kinds`
theorem BlockRows.not_quotient {rows₀ : List Row} {flagged : List Name} {b : BlockDecl} {rs : List Row}
    (h : BlockRows rows₀ flagged b rs) : ∀ r ∈ rs, ∀ qk fam eqName, r.kind ≠ .quotient qk fam eqName

theorem BlockRows.rename {sp : List Name} {before before' : List Entry} {flagged flagged' : List Name}
    {b : BlockDecl} {rs : List Row} {φ : Renaming}
    (hrows : BlockRows (logical before) flagged b rs)
    (hcone : ∀ r ∈ cone sp before (.inductive b.params b.types) rs, r.rename φ ∈ logical before')
    (hrec : RecStable φ rs)
    (hfresh : BlockFresh (logical before') flagged' (rs.map (·.rename φ))) :
    BlockRows (logical before') flagged' (b.rename φ) (rs.map (·.rename φ))

theorem BlockRows.primary_mem {rows₀ : List Row} {flagged : List Name} {b : BlockDecl} {rs : List Row}
    (h : BlockRows rows₀ flagged b rs) :
    b.types ≠ [] ∧ ∀ t ∈ b.types, t.sig.name ∈ rs.map (·.name) ∧ ∀ c ∈ t.ctors, c.sig.name ∈ rs.map (·.name)

-- corollary of `kinds`
theorem BlockRows.not_axiom {rows₀ : List Row} {flagged : List Name} {b : BlockDecl} {rs : List Row}
    (h : BlockRows rows₀ flagged b rs) : ∀ r ∈ rs, r.kind ≠ .axiom

theorem BlockRows.flagged_rows {rows₀ : List Row} {flagged : List Name} {b : BlockDecl} {rs : List Row}
    (h : BlockRows rows₀ flagged b rs)
    (hflag : (b.types.all fun t => !t.unsafeFlag && t.ctors.all (!·.unsafeFlag)) = false) :
    ∀ r ∈ rs, r.unsafeFlag = true ∨ r.partialFlag = true

theorem BlockRows.row_name_shape {rows₀ : List Row} {flagged : List Name} {b : BlockDecl} {rs : List Row}
    (h : BlockRows rows₀ flagged b rs) :
    ∀ r ∈ rs,
      (∃ t ∈ b.types, r.name = t.sig.name ∨ ∃ c ∈ t.ctors, r.name = c.sig.name) ∨
      (∃ t ∈ b.types, r.name = .str t.sig.name "rec") ∨
      (∃ t₀ k, b.types.head? = some t₀ ∧ 1 ≤ k ∧ r.name = .str t₀.sig.name s!"rec_{k}")

theorem BlockRows.recRows {rows₀ : List Row} {flagged : List Name} {b : BlockDecl} {rs : List Row}
    (h : BlockRows rows₀ flagged b rs) :
    ∀ r ∈ rs, ∀ np ni ctors rec refl nst all res idx n,
      r.kind = .former np ni ctors rec refl nst all res idx →
      (n = .str r.name "rec" ∨
        (all.head? = some r.name ∧ ∃ k : Nat, 1 ≤ k ∧ k ≤ nst ∧ n = .str r.name s!"rec_{k}")) →
      ∃ r' ∈ rs, r'.name = n ∧ ∃ p i m mi rules kk T, r'.kind = .recursor p i m mi rules kk T
```

*Proofs.* `fresh` and `reservedOK` are the first two conjuncts of `BlockRows`. `kinds`: in both layouts the length clause splits `rs` into the formers, the constructors and the recursors, and each range fixes the kind (`.former`, `.ctor`, `.recursor`). `not_quotient` and `not_axiom` follow from `kinds` by the distinctness of `Kind`'s constructors, so they are proved outside this file's definition of `BlockRows` and are not separate obligations of the layout. `rename`: freshness is the hypothesis; `ReservedOK` of a renamed row does not depend on the row list (`reservedOK_inductive_rows_indep`) and a `Renaming` is injective and fixes the reserved names; `isUnsafe` is preserved (`BlockDecl.isUnsafe_rename`); the unsafe layout has no lookup and commutes with `φ`, with `RecStable φ rs` for the two recursor name forms; the safe layout is `blockLayoutPos_rows_rename` at `rows' := logical before'`, whose `syn.keep` the existential over `syn` absorbs. Milestone 6's Lemma M3 uses `rename` at `flaggedNames before` and `flaggedNames before'` for its inductive arm. `primary_mem`: the first clause of both layouts is `b.types ≠ []`, a former's row is at its position under `SigEq`, and the constructor rows are in `Forall₂` with the submitted constructors under `SigEq`. `flagged_rows`: if a type is unsafe the block is unsafe and `BlockUnsafeLayout` flags every row; if only a constructor is unsafe, the header clause of `BlockLayoutPos` fails and `BlockRows` has no inhabitant. `row_name_shape`: formers and constructors by `SigEq`; the recursor names are explicit in `BlockUnsafeLayout` and, for a safe block, the consequence of `GenRestoreOK` stated at the end of 1.3.4. Milestone 5's assembly uses these four. `recRows`: every name `IsGeneratedRecName` reserves for a former of the block is a recursor row of the block. A former row carries the registry length as `nst` and the block's type names as `all`, so `all.head?` picks the first type; the recursor rows named `T.rec` for every type and `T₀.rec_{a+1}` for `a < nst` are explicit in `BlockUnsafeLayout` and are the consequence of `GenRestoreOK` at the end of 1.3.4 for a safe block, with `.recursor` kinds from `InstalledPackageT`. Milestone 6's import step uses it: a generated recursor name of a former imported earlier in the same section is then a row name, so freshness against row names covers it. It also uses `kinds`: a row of one of the three kinds lies in an entry whose declaration is an inductive block, since the other arms of `RowsOf` fix their rows' kinds, which is what carries a block's siblings from the writer's cone to the receiver's.

**Host-parametric `BlockCheckEv`, `block_wf`, `block_supported`, and structural `extendBlock`.** `BlockEv (P : Pred) (b : BlockDecl) (syn : BlockSyn b) : Type`, `Roles.snocInd`, `blockSig`, `blockOf`, `blockDecor`, and `blockBind` (with `blockBind_here`, `blockBind_inj`, `blockBind_fresh`) are defined in full in §1.3 below. To avoid dependent-match casts in `extendBlock`, `BlockCheckEv` is a function type over `b.isUnsafe = false`:

```lean
/-- Host-parametric check evidence behind `Model.Step.CheckEv` for `.inductive`.
Vacuous when `b.isUnsafe = true` or when a host row already uses one of `rs`'s names (the
freshness antecedent lets §1.3 build `axRoles` by plain iterated `Roles.snocConst` without
shadowing, while `extendBlock` discharges it from `BlockFresh`); strictly positive in `P.rows`
otherwise. -/
def BlockCheckEv (P : Pred) (b : BlockDecl) (rs : List Row) : Type :=
  b.isUnsafe = false → (∀ r ∈ rs, r.name ∉ P.rows.map (·.name)) →
    Σ syn : BlockSyn b, PLift (BlockLayoutPos P.rows b syn rs) × BlockEv P b syn
```

**Building the predecessor.** In `Model/Inductive.lean`, `extendBlock` applies `extendBlock_of_supported` to `block_supported`. On an unsafe block the predecessor stays `P`. On a safe block the proof takes freshness and reserved-name validity from `BlockRows`. Freshness discharges the second premise of `BlockCheckEv`, which supplies `syn`, the positive layout `hpos` and the evidence `bev` together. This keeps the evidence and its layout on the same syntax.

Let `bev' := canonBlockEv P b syn hpos hres bev` where `hres` is the reserved-name proof. In `Model/Inductive/BlockPred.lean`, `extendBlock_of_supported` applies the support function to `P`, `hpos`, `bev'` and `hprov : P.Provenance`. It passes the resulting `Entry.SetSupported` proof to `blockPred`. That constructor uses `blockOf P b syn bev'` for the new entry and `blockRoles P b syn bev'` for the roles. The two obligations in `Model/Inductive/Corresp.lean` are distinct. `block_wf` supplies `EnvWF` of the extended environment and `blockOf_rowsDenote` supplies `RowsDenote` at those roles for `P.rows ++ rs`.

**Using the predecessor.** `extendBlock_rows` appends the rows whose unsafe and partial flags are both false. In `Statement/RealizesStep.lean`, `extendBlock_envExtends` and `extendBlock_realizes` split on the safety of all formers and constructors. On the unsafe branch `extendBlock_unsafe` gives equality with `P`. On the safe branch `extendBlock_safe_shape` gives the single new inductive entry, extension of the old roles and the coordinates and metadata of the new names. This is the inductive step in [milestone 1a](stateful-layer-m1a.md) §5 used by [milestone 5](stateful-layer-end.md) §2.3. The next step obtains provenance from `provenance_block` through `extendPred_provenance` ([provenance.md](stateful-layer-m1c/provenance.md) §3).

### 1.3 Typed evidence (`BlockEv`), generation/restoration (`GenRestoreOK`), and `Roles.snocInd`

Typed by Fable. Trunk references are to `origin/kernel-metatheory` `6204f4b7d8`, with `T/` for `kernel/verification/refinement/theory/SessionTheory/`; all are *read*. The Lean text of this section is not compiled.

`BlockEv P b syn` is the trunk's `CheckedBlock syn W` (`T/Inductive/Checked.lean:271-300`) with the predecessor world replaced by the host `P` and every reading of a located cell tree replaced by a `Reads` of a closed tree. The typed part is reused as it is: `FormerEv`, `EntryEv`, `ExitEv`, `CtorEv`, `PubCtorEv`, `SupportEv`, `SupportTyped`, `Qualifies` (`T/Inductive/Evidence.lean:25-208`) and `axEnv`, `axEnvPrefix`, `famAxSigs`, `famAxPrefix`, `famAxHeadOf` (`T/Inductive/FamAx.lean:23-154`) mention only a `Metalean` environment and dimensions, so `Model/Inductive.lean` imports `SessionTheory.Inductive.Evidence`. Only what ties trees to those expressions is new.

#### 1.3.1 Closing an open tree

The layout keeps private families as `SessionHead.priv a`, so that no clause of `BlockLayoutPos` speaks of a name that the host must not have. A reading needs names, because `Reads` resolves a constant through `Roles.coord : Name → Option RoleCoord`. The evidence therefore carries its own choice of private names, fresh at its host.

```lean
def SessionHead.close (priv : Nat → Name) : SessionHead → Name
  | .name n => n
  | .priv a => priv a

/-- Structural: `.const h us ↦ .const (h.close priv) us`, `.proj h i s ↦ .proj (h.close priv) i (s.close priv)`,
every other constructor of `OpenTerm` to the constructor of `Term` of the same name. -/
def OpenTerm.close (priv : Nat → Name) : OpenTerm → Term

/-- `priv a := .num .anonymous (m + a)` with `m` above every `k` such that `.num .anonymous k ∈ avoid`. -/
theorem exists_fresh_names (avoid : List Name) :
    ∃ priv : Nat → Name, Function.Injective priv ∧ ∀ a, priv a ∉ avoid
```

A closed tree that has no private head closes to the same `Term` whatever `priv` is; for a tree of the submitted block that `Term` is the submitted one (`OpenTerm.close_toOpen : t.toOpen.close priv = t`, by induction).

#### 1.3.2 Roles over a family-axiom world

`axEnvAux E₀ A i hi` is `E₀` followed by `i` entries `.axiom _` (`T/Inductive/FamAx.lean:78-82`), so its role map is `i` applications of the landed `Roles.snocConst` (`Model/Const.lean:61-65`).

```lean
variable {ζ₀ : Sigs} {E₀ : Env ζ₀} {ℓ₀ k : Nat}

def axPre (pre : Env.Prefix punitEnv E₀) (A : Fin k → Expr ζ₀ ℓ₀ 0) :
    (i : Nat) → (hi : i ≤ k) → Env.Prefix punitEnv (axEnvAux E₀ A i hi)
  | 0, _ => pre
  | i + 1, hi => (axPre pre A i (Nat.le_of_succ_le hi)).step

/-- `ρ` extended by `names j ↦ .const .axiom ℓ₀ (famAxHeadOf ζ₀ ℓ₀ i j)` for `j < i`. -/
def axRoles {pre : Env.Prefix punitEnv E₀} (ρ : Roles E₀ pre) (A : Fin k → Expr ζ₀ ℓ₀ 0)
    (names : Fin k → Name) (hinj : Function.Injective names) (hfresh : ∀ j, ρ.coord (names j) = none) :
    (i : Nat) → (hi : i ≤ k) → Roles (axEnvAux E₀ A i hi) (axPre pre A i hi)
  | 0, _ => ρ
  | i + 1, hi =>
      (axRoles ρ A names hinj hfresh i (Nat.le_of_succ_le hi)).snocConst
        (.axiom ((A ⟨i, hi⟩).map (famAxPrefix ζ₀ ℓ₀ i))) (names ⟨i, hi⟩)
        (axRoles_coord_none ρ A names hinj hfresh i _ (names ⟨i, hi⟩) (hfresh _) (fun j hj h => by
          have := hinj h; omega))

theorem axRoles_coord_none … (n : Name) (hn : ρ.coord n = none) (hne : ∀ j : Fin k, j.val < i → names j ≠ n) :
    (axRoles ρ A names hinj hfresh i hi).coord n = none
theorem axRoles_coord_fam … (j : Fin k) (hj : j.val < i) :
    (axRoles ρ A names hinj hfresh i hi).coord (names j) = some (.const .axiom ℓ₀ (famAxHeadOf ζ₀ ℓ₀ i ⟨j.val, hj⟩))
theorem axRoles_extends … :
    Roles.Extends ρ (axRoles ρ A names hinj hfresh i hi) (axEnvPrefix E₀ A i hi)
theorem Roles.Extends.trans : Roles.Extends ρ₀ ρ₁ e₁ → Roles.Extends ρ₁ ρ₂ e₂ → Roles.Extends ρ₀ ρ₂ (e₁ ≫ e₂)
```

*Proofs.* `axRoles_coord_none` and `axRoles_coord_fam` by induction on `i`, unfolding `Roles.snocConst` (its `coord` is `if n = name then some (.const ck nl .here) else (ρ.coord n).map (RoleCoord.map (.step .refl))`) and `famAxHeadOf` (`.here` at `j = i`, `.there` below). They are stated before `axRoles` in the file as one mutual recursion with it, or `axRoles` takes the freshness of step `i` as a `have` proved by well-founded recursion on `i`; either form is fine. `axRoles_extends` by induction with `Roles.snocConst_extends` (`Model/Const.lean:108-121`) and `Roles.Extends.trans`, whose three fields compose (`pre_sigs` by associativity of `Sigs.Prefix.trans`, `coord_mono` and `indDecor_mono` by `RoleCoord.map` and `IndBlockDecor.map` functoriality). ∎

Why the names can be assumed unbound. `Checks` asks for the evidence at every host of the cone, and a host may hold an unrelated row under one of the block's names; there `snocConst` would shadow it and `Roles.Extends` would fail. `BlockCheckEv` (1.2) therefore has the antecedent `∀ r ∈ rs, r.name ∉ P.rows.map (·.name)`, under which every former name of the block is unbound in `P.ρ` by `P.denotes.dom` (`Model/Pred.lean:295`). The private names are unbound by the evidence's own `priv_fresh`.

#### 1.3.3 The structure

Fix `P : Pred`, a safe block `b`, and `syn : BlockSyn b`. Write `p := b.types.length`, `r := syn.registry.length`, `ℓ₀ := syn.universes.length`. `ctorsOfT` and `memberCountT` are those of 1.1; `supportFins`, `Fixed`, `EliminationEv` are the trunk definitions of those names read over `BlockSyn` (`T/Inductive/Checked.lean:27-48, 222-224`); none of them reads a cell. Where the trunk writes `syn.pubToExp s c` for the expanded constructor of a public one, this section writes `c.cast (dims_prim_ctors s)`, the same index.

```lean
structure BlockEv (P : Pred) (b : BlockDecl) (syn : BlockSyn b) : Type where
  universes_nodup : syn.universes.Nodup
  primNames_nodup : (b.types.map (·.sig.name)).Nodup
  /-- Names for the private families, fresh at this host. -/
  priv : Nat → Name
  priv_inj : Function.Injective priv
  priv_fresh : ∀ a, priv a ∉ P.rows.map (·.name) ∧ priv a ∉ blockRowNames b syn
  /-- The block's own names are unbound at this host (supplied by the antecedent of `BlockCheckEv`). -/
  names_fresh : ∀ n ∈ blockRowNames b syn, n ∉ P.rows.map (·.name)
  fe : FormerEv P.E syn.universes.length (b.types.length + syn.registry.length)
  np_eq : fe.np = b.params
  entry : (a : Fin syn.registry.length) → EntryEv fe a
  entryDecor : (a : Fin syn.registry.length) → IndBlockDecor P.E (entry a).η
  entryDecor_eq : ∀ a, P.ρ.indDecor (entry a).η = some (entryDecor a)
  ctor : (j : Fin (memberCountT b syn.registry)) → Fin (ctorsOfT syn.outss j.val) → CtorEv fe j
  pubCtor : (s : Fin b.types.length) → Fin ((b.types[s]).ctors.length) → PubCtorEv fe s
  dims_idx : ∀ j, fe.nidx j = syn.arity j.val
  dims_ctor : ∀ j c, (ctor j c).nf = (syn.fields j c).length
  dims_pub : ∀ s c, (pubCtor s c).nf = (syn.pubFields s c).length
  dims_prim_ctors : ∀ s : Fin b.types.length, (b.types[s]).ctors.length = ctorsOfT syn.outss s.val
  dims_aux_ctors : ∀ a : Fin syn.registry.length,
    (entry a).J.nctors (entry a).sort = ctorsOfT syn.outss (b.types.length + a.val)
  dims_aux_nf : ∀ (a : Fin syn.registry.length) (c : Fin ((entry a).J.nctors (entry a).sort)),
    (ctor (Fin.natAdd b.types.length a) (c.cast (dims_aux_ctors a))).nf =
      (entry a).J.allCtorArity (.inl (entry a).sort) c
  nf_eq : ∀ s c, (pubCtor s c).nf = (ctor (Fin.castAdd _ s) (c.cast (dims_prim_ctors s))).nf
  support : ∀ s c, Qualifies fe (fun s => (b.types[s]).ctors.length) s →
    ∀ g, SupportEv fe (ctor (Fin.castAdd _ s) (c.cast (dims_prim_ctors s))) (pubCtor s c) (nf_eq s c)
      (fun g => supportFins (syn.pubFields s c) g.val) g
  inc : ∀ s c (_ : Qualifies fe (fun s => (b.types[s]).ctors.length) s)
    (g : Fin (ctor (Fin.castAdd _ s) (c.cast (dims_prim_ctors s))).nf)
    (i : Fin (supportFins (syn.pubFields s c) g.val).length),
    Fin (fe.np + (supportFins (syn.pubFields s c)
      (supportField fe g ((supportFins (syn.pubFields s c) g.val).get i)).val).length) → Fin (fe.np + i)
  inc_eq : ∀ s c hq g i v,
    (supportThin (np := fe.np) (supportFins (syn.pubFields s c) g.val) i.val i.isLt.le (inc s c hq g i v)).val =
      (supportThin (np := fe.np) (supportFins (syn.pubFields s c)
        (supportField fe g ((supportFins (syn.pubFields s c) g.val).get i)).val)
        _ (Nat.le_refl _) v).val
  supported : ∀ s c hq g, SupportTyped fe (support s c hq) (inc s c hq) g
  reads : RootReadsT P syn priv fe ctor pubCtor ∧ FieldReadsT P syn priv fe ctor dims_ctor ∧
    ExitReadsT P syn priv fe ctor dims_ctor ∧ ReturnReadsT P syn priv fe ctor ∧
    PublicReadsT P syn priv fe pubCtor ∧ EntryReadsT P syn priv fe entry ∧ FormerReadsT P syn fe
  restrictedReads : SupportReadsT P syn priv fe ctor pubCtor nf_eq support inc
  elimination : syn.EliminationEv fe ctor dims_ctor
```

`universes_nodup` and `primNames_nodup` are stored because `BlockEv` does not take the layout: `Reads` needs the first, and `axRoles` needs its `names` injective, which for `primNames` is the second and for `Fin.append primNames (fun a => priv a.val)` follows from it with `priv_inj` and `priv_fresh`. `blockRowNames b syn` is the list of names the layout gives to the rows of `rs` (formers, constructors, primary and auxiliary recursors), a function of `b` and `syn.registry.length`; `names_fresh` is stored so that every later construction has it without a side argument. Storing `entryDecor`, `entryDecor_eq`, `dims_prim_ctors`, `dims_aux_ctors`, and `dims_aux_nf` eliminates every `Option` fallback from `blockSig`, `blockOf`, and `blockDecor` (making `AuxSort.{nctors_eq,ctorArity_eq}` hold by `rfl`): M3 discharges `entryDecor`/`entryDecor_eq` directly from `P.denotes.bound` (`RolesBound`, `Model/Pred.lean:296`), `dims_prim_ctors` from `ReplaceQueueAt` preserving primary constructor counts, and `dims_aux_ctors`/`dims_aux_nf` from `P.denotes.reads` on the container rows together with `ContainerCatalogueT`, `ReplaceQueueAt`, and `dims_ctor`. The field `catalogue` of `CheckedBlock` is not here: it is the positive catalogue clause of `BlockLayoutPos`.

The eight reading predicates are `RootReadings`, `FieldReadings`, `ExitReadings`, `ReturnReadings`, `PublicReadings`, `EntryReadings`, `FormerReadings`, `SupportReadings` of `T/Inductive/Checked.lean:65-270`, clause for clause, under this table.

| On trunk | Here |
| --- | --- |
| `W.E`, `W.pub index h q.after`, `W.pub index h q.before` | `P.E`, `P.ρ` |
| public world `axWorld W A (primaryPlacements syn) p _` with table `axiomTable … A (primaryPlacements syn)`, `A s := fe.A (Fin.castAdd r s)` | `fe.pubEnv` with `ρpub := axRoles P.ρ A primNames _ _ p (Nat.le_refl p)`, `primNames s := (b.types[s]).sig.name` |
| expanded world `axWorld W fe.A (memberPlacements syn) (p + r) _` with table `axiomTable … fe.A (memberPlacements syn)` | `fe.expEnv` with `ρexp := axRoles P.ρ fe.A (Fin.append primNames (fun a => priv a.val)) _ _ (p + r) (Nat.le_refl _)` |
| `ExprDenotes index E .all B q.x.node q.x.level syn.universes syn.universes_nodup Ξ φ e X` at a located root `e` with tree `t` | `Reads E .all ρ syn.universes universes_nodup Ξ φ (t.close priv) X ∧ ProjTeleOK E ρ (t.close priv) X` |
| `TreeReads (index := index) E B q.x syn.universes syn.universes_nodup Ξ φ t X` | the same pair |
| `UnivDenotes index q.after.level syn.universes syn.universes_nodup l u` | `ULevel.Denotes syn.universes l u` |
| `(syn.genP[i]).2` and `((syn.genSorts j).indices[i]).2` in `FormerReadings`, which are trees over `GenHead` here | `(t.close priv)` with `GenTerm.close priv : GenTerm → Term` sending `.name n ↦ n`, `.privFam a ↦ priv a` and the two heads that never occur in a generator input, `.privCtor _ _` and `.privRec _`, to `.anonymous` |
| `localMap xs n` over handles | `localMap xs n` over the `Nat` ids of the opened binders of `syn`, same definition (`T/Inductive/Checked.lean:90-93`) |
| `(syn.former j).1`, `(syn.pubRoot s c).1`, `(syn.expandedRoot j c).1`, and the `.2.1` trees | the tree fields `syn.former j`, `syn.pubRoot s c`, `syn.expandedRoot j c` |
| `W.coord (syn.registry[a]).key.containerOcc = some (.ind (entry a).η (entry a).sort)` | `P.ρ.coord (syn.registry[a]).key.containerOcc = some (.ind (entry a).η (entry a).sort)` |
| `syn.template (syn.privFam a) = some t ∧ spine t = (.const n us, args)` (the saved container application of entry `a`), with `us` and `args` read | the key of the entry: `us := (syn.registry[a]).key.rawLevels.map ULevel.ofRaw` and `args := (syn.registry[a]).key.abstractedParams.map OpenTerm.ofDExpr`. The abstracted parameters are de Bruijn over the block parameters (`privApp`, `T/DiscoverRun.lean:257-259`), so each is read at the telescope `fe.paramsUp p` with the empty free map, where `Reads.bound` sends index `i` to variable `np - 1 - i` |
| `HEq Γ …`, `HEq X …` between expressions over `V.1.ζ` and over `famAxSigs …` | plain equalities: `fe.pubEnv` and `fe.expEnv` are environments over `famAxSigs P.ζ ℓ₀ p` and `famAxSigs P.ζ ℓ₀ (p + r)` definitionally, so the existentials over `Γ` and `X` are eliminated and each clause states the reading at the evidence's own expression |

The pair "`Reads` and `ProjTeleOK`" is what 3.2 item 4 calls a certified reading; the trunk's uncertified `ExprDenotes` in `CheckedBlock` is strengthened here because `RowsDenote` is stated with certified readings (`RowReadsT`, `Model/Pred.lean:126-127`) and nothing may have to be recovered later.

*What a caller must supply, in words.* For every host: the formers' types read as `fe.A j` in `P.E`; each public constructor's type reads as `(pubCtor s c).ty` in the public world; each expanded constructor's type reads as `(ctor j c).ty` in the expanded world; each opened field domain, unannotated domain, exit tail, exit argument domain, exit index and return index reads as the corresponding component of `CtorEv` and `ExitEv` over the telescope of the parameters and the earlier fields; each registry entry's saved levels and parameters read as `(entry a).us` and `(entry a).d`; the generator's parameter and index binders read as types convertible to the entries of `fe.params` and `fe.indices j`; and for a qualifying constructor the support items read over their own support. These are the judgments and readings a successful `check_block` establishes (section 2), and M3 produces them at the names `priv` it picks with `exists_fresh_names (P.rows.map (·.name) ++ blockRowNames b syn)`.

*Equivariance is not needed.* `BlockEv` is never transported between hosts: `Checks` quantifies over hosts and M3 builds the evidence at each. Only `BlockLayoutPos` is transported (`blockLayoutPos_hosts`).

#### 1.3.4 Generation and restoration (`GenRestoreOK`)

The kernel generates the recursors of the expanded block, in which the auxiliary families, their constructors and their recursors are private, and then restores the private heads to their public forms. The layout says the same thing on trees over `GenHead`. Four trunk definitions are pure functions of trees and are ported word for word; what is new is that the restoration maps are functions of the registry, with private constructors and recursors as structural heads (`.privCtor a c`, `.privRec a`) where the trunk decodes spelled names (`RestoreMapsOK`, `T/Inductive/BlockSyntax.lean:270-300`).

```lean
def SessionHead.toGen : SessionHead → GenHead
  | .name n => .name n
  | .priv a => .privFam a

abbrev GenTerm := OpenTermH GenHead
def OpenTerm.toGen (t : OpenTerm) : GenTerm := t.mapHead SessionHead.toGen
def OpenBinderT.toGen (x : OpenBinderT) : OpenBinderH GenHead := (x.1, x.2.toGen)

/-- `some` exactly when every head is `.name _`: `.const (.name n) us ↦ .const n us`,
`.proj (.name n) i s ↦ .proj n i s'`, the other constructors to those of `Term` of the same name. -/
def GenTerm.toTerm? : GenTerm → Option Term

/-- One generated recursor before restoration. -/
structure GeneratedMemberG where
  name : GenHead
  universes : List Name
  type : GenTerm
  owner : GenHead
  nparams : Nat
  nindices : Nat
  nmotives : Nat
  nminors : Nat
  k : Bool
  rules : List (GenHead × Nat × GenTerm)

def GeneratedMemberG.toMemberT? (m : GeneratedMemberG) : Option GeneratedMemberT   -- every head `.name _`; `rules` to `Rule`s
```

*Ports.* Each of the following is the trunk definition of the same name without the final `T`, in `T/Inductive/Generate.lean`, under one substitution: a handle used as a binder id becomes `Nat`; a handle used as a family, recursor or constructor head becomes `GenHead`; a level handle becomes `ULevel`; the list of recursor universe names becomes `List Name`; `BlockRaw H` becomes `GenTerm`; `GenSort`, `GenCtor`, `GenIH` become `GenSortT`, `GenCtorT`, `GenIHT`; and `apps`, `vars`, `spine`, `substOne`, `bindRaw` are those of 1.1.

```lean
def GenerateViewsT {k : Nat} (P : List (OpenBinderH GenHead)) (sorts : Fin k → GenSortT k)
    (blockLevels recLevels : List ULevel) (recNames : List Name) (elim : ULevel) (kFlag : Bool) :
    List GeneratedMemberG                                         -- `GenerateViews`, `:66-93`
def ScopedG (xs : List Nat) (d : Nat) : GenTerm → Prop           -- `Scoped`, `:97-104`
def BinderScopeG (xs : List Nat) : List (OpenBinderH GenHead) → Prop   -- `BinderScope`, `:107-109`
def GenInputWFT {k : Nat} (P : List (OpenBinderH GenHead)) (s : Fin k → GenSortT k) (arity : Fin k → Nat)
    (shape : (j : Fin k) → (c : Fin (s j).ctors.length) → Fin ((s j).ctors[c].fields.length) → Option Nat) :
    Prop                                                          -- `GenInputWF`, `:119-137`
def instLamsT : GenTerm → List GenTerm → Option GenTerm           -- `instLams`, `:157-160`
def restoreExprT (P : List (OpenBinderH GenHead)) (template : GenHead → Option GenTerm)
    (recName : GenHead → Option GenHead) : GenTerm → Option GenTerm    -- `restoreExpr`, `:166-196`
def restoreBindersT …  : GenTerm → Option GenTerm                 -- `restoreBinders`, `:207-213`
def RestoreViewsT (registryEmpty : Bool) (P : List (OpenBinderH GenHead)) (template : GenHead → Option GenTerm)
    (recName ownerName ctorLabel : GenHead → Option GenHead) (G : List GeneratedMemberG) :
    Option (List GeneratedMemberG)                                -- `RestoreViews`, `:217-226`
```

*The restoration maps.*

```lean
/-- Replace the loose bound index `xs.length - 1 - i` above the binders by the local `xs[i]`. -/
def OpenTermH.openAt {Hd : Type} (xs : List Nat) (t : OpenTermH Hd) : OpenTermH Hd :=
  t.mapVars (fun d i => if h : d ≤ i ∧ i - d < xs.length then .free (xs[xs.length - 1 - (i - d)]'(by omega)) else .bound i)
    (fun _ x => .free x) 0

/-- The saved application of the entry with key `key`, headed by `n` (its container, or one of that
container's constructors), over the parameter locals of `P`. -/
def auxTemplate (P : List (OpenBinderH GenHead)) (key : AuxKeyAt SessionHead Name) (n : Name) : GenTerm :=
  (((key.abstractedParams.map OpenTerm.ofDExpr).foldl .app
      (.const (.name n) (key.rawLevels.map ULevel.ofRaw))).toGen).openAt (P.map Prod.fst)

structure RestoreMaps where
  template : GenHead → Option GenTerm
  recName : GenHead → Option GenHead
  ownerName : GenHead → Option GenHead
  ctorLabel : GenHead → Option GenHead

def restoreMaps (b : BlockDecl) (syn : BlockSyn b)
    (ctorNames : Fin syn.registry.length → List Name) : RestoreMaps where
  template
    | .privFam a => if h : a < syn.registry.length then
        some (auxTemplate syn.genP syn.registry[a].key syn.registry[a].key.containerOcc) else none
    | .privCtor a c => if h : a < syn.registry.length then
        ((ctorNames ⟨a, h⟩)[c]?).map (auxTemplate syn.genP syn.registry[a].key) else none
    | _ => none
  recName
    | .privRec a => (b.types[0]?).map fun t => .name (.str t.sig.name s!"rec_{a + 1}")
    | _ => none
  ownerName
    | .privFam a => (syn.registry[a]?).map fun e => .name e.key.containerOcc
    | _ => none
  ctorLabel
    | .privCtor a c => if h : a < syn.registry.length then ((ctorNames ⟨a, h⟩)[c]?).map .name else none
    | _ => none
```

The abstracted parameters of a key are de Bruijn over the block parameters (`privApp`, `T/DiscoverRun.lean:257-259`); `openAt` puts the parameter locals back, which is the trunk's `OpenDecodes … ps 0 t (key.abstractedParams.foldl .app …)` read from right to left (`T/Inductive/BlockSyntax.lean:236-249, 282-284`).

*The generator's input.*

```lean
def GenSortOfT {k : Nat} (isFirst : Bool) (genP : List (OpenBinderH GenHead))
    (former : OpenTerm) (s : GenSortT k) : Prop :=
  ∃ (P' idx : List OpenBinderT) (l : ULevel),
    P'.map Prod.fst = genP.map Prod.fst ∧
    (isFirst = true → P'.map OpenBinderT.toGen = genP) ∧
    idx.map OpenBinderT.toGen = s.indices ∧
    FormerOpensT former (P' ++ idx) (.sort l)

def recShapeT (P earlier args : List (OpenBinderH GenHead)) (head : GenTerm) (indices : List GenTerm) :
    GenTerm :=
  OpenTermH.bindRaw false (P ++ earlier ++ args) (head.apps (OpenTermH.vars P ++ indices))

/-- `GenCtorOf` (`T/Inductive/BlockSyntax.lean:204-221`): the expanded root opened at the generator
parameters, its written domains stripped of gadgets, its return indices, and one induction
hypothesis per recursive exit, in written order, reopening that exit's recursive shape. -/
def GenCtorOfT (unary binary : List Name) (genP : List (OpenBinderH GenHead)) (root : OpenTerm)
    (memberHead : Nat → Option GenTerm) {p r k : Nat} (exits : List (FieldExitT p r))
    (shapes : List (Option GenTerm)) (j : Nat) (gc : GenCtorT k) : Prop :=
  (∃ (own written stripped : List OpenBinderT) (ret : OpenTerm),
    own.map Prod.fst = genP.map Prod.fst ∧
    root = OpenTermH.bindRaw false own (OpenTermH.bindRaw false written ret) ∧
    List.Forall₂ (fun w f => w.1 = f.1 ∧ UnannotatesT unary binary w.2 f.2) written stripped ∧
    stripped.map OpenBinderT.toGen = gc.fields ∧
    ∃ hd, memberHead j = some hd ∧ ret.toGen.spine = (hd, OpenTermH.vars genP ++ gc.resultIndices)) ∧
  exits.length = gc.fields.length ∧ shapes.length = gc.fields.length ∧
  gc.ihs.map (fun ih => ih.field.val) = (List.range gc.fields.length).filter (fun g =>
    match exits[g]? with
    | some (.recursive _ _) => true
    | _ => false) ∧
  ∀ ih ∈ gc.ihs, ∃ t indices shape, exits[ih.field.val]? = some (.recursive t indices) ∧
    ih.target.val = (match t with | .inl s => s.val | .inr a => p + a.val) ∧
    shapes[ih.field.val]? = some (some shape) ∧
    ∃ hd, memberHead ih.target.val = some hd ∧
      OpenTermH.openPis shape (OpenTermH.vars genP ++ OpenTermH.vars (gc.fields.take ih.field.val)) =
        some (OpenTermH.bindRaw false ih.args (hd.apps (OpenTermH.vars genP ++ ih.indices)))
```

*The installed recursor rows.*

```lean
/-- Every universe parameter occurring in `l` belongs to `ps`. -/
def ULevel.ParamsIn (ps : List Name) : ULevel → Prop
  | .zero => True
  | .succ l => l.ParamsIn ps
  | .max a b => a.ParamsIn ps ∧ b.ParamsIn ps
  | .imax a b => a.ParamsIn ps ∧ b.ParamsIn ps
  | .param n => n ∈ ps

/-- Every universe parameter occurring anywhere in `t` belongs to `ps`. -/
def Term.LevelsIn (ps : List Name) : Term → Prop
  | .bound _ | .free _ | .natLit _ | .strLit _ => True
  | .sort l => l.ParamsIn ps
  | .const _ ls => ∀ l ∈ ls, l.ParamsIn ps
  | .app f a => f.LevelsIn ps ∧ a.LevelsIn ps
  | .lam t b | .pi t b => t.LevelsIn ps ∧ b.LevelsIn ps
  | .letE t v b => t.LevelsIn ps ∧ v.LevelsIn ps ∧ b.LevelsIn ps
  | .proj _ _ s => s.LevelsIn ps

/-- `t` contains a `.const n ls` node at some position. -/
def Term.HasConst (n : Name) (ls : List ULevel) : Term → Prop
  | .const n' ls' => n' = n ∧ ls' = ls
  | .app f a => f.HasConst n ls ∨ a.HasConst n ls
  | .lam t b | .pi t b => t.HasConst n ls ∨ b.HasConst n ls
  | .letE t v b => t.HasConst n ls ∨ v.HasConst n ls ∨ b.HasConst n ls
  | .proj _ _ s => s.HasConst n ls
  | .bound _ | .free _ | .natLit _ | .strLit _ | .sort _ => False

/-- The rows after the formers and the public constructors are the restored package, in order.
Trees are compared up to the value of their levels, as in the δ-step of 1.2, so the installed tree's
own levels are bounded separately: equal values do not bound the parameters a level mentions.
Occurrences of the package's own recursor names in a rule's right-hand side keep the row's literal
universe parameters (`Recursors::rule` emits `constant(self.names[*j], self.levels)` with
`self.levels = param_levels(recps)`, `inductive.rs:1349, 1358, 1936`, preserved by
`restore_binders` at `:3294`). -/
def InstalledPackageT (rs : List Row) (p totalCtors : Nat) (G : GeneratedPackageT) : Prop :=
  rs.length = p + totalCtors + G.length ∧
  ∀ j : Fin G.length, ∃ r, rs[p + totalCtors + j.val]? = some r ∧
    r.name = G[j].name ∧ r.params = G[j].universes ∧ r.unsafeFlag = false ∧ r.partialFlag = false ∧
    OpenTermH.LvlMapEq G[j].type.toOpen r.type.toOpen ∧ r.type.LevelsIn r.params ∧
    ∃ rules, r.kind = .recursor G[j].nparams G[j].nindices G[j].nmotives G[j].nminors rules G[j].k G[j].owner ∧
      List.Forall₂ (fun (ri gi : Rule) => ri.ctor = gi.ctor ∧ ri.nfields = gi.nfields ∧
        OpenTermH.LvlMapEq gi.rhs.toOpen ri.rhs.toOpen ∧ ri.rhs.LevelsIn r.params ∧
        ∀ n ls, ri.rhs.HasConst n ls → n ∈ G.map (·.name) → ls = r.params.map ULevel.param)
        rules G[j].rules
```

*The clause.* Write `p := b.types.length`, `r := syn.registry.length`, `k := memberCountT b syn.registry`, and for `j : Fin k`:

```lean
def famHead (b : BlockDecl) (syn : BlockSyn b) (j : Nat) : Option GenHead :=
  (memberHeadT b syn.registry j).map SessionHead.toGen
def recHead (b : BlockDecl) (syn : BlockSyn b) (j : Nat) : Option GenHead :=
  if h : j < b.types.length then some (.name (.str (b.types[j]).sig.name "rec"))
  else if j - b.types.length < syn.registry.length then some (.privRec (j - b.types.length)) else none
def ctorHead (b : BlockDecl) (syn : BlockSyn b) (j c : Nat) : Option GenHead :=
  if h : j < b.types.length then ((b.types[j]).ctors[c]?).map fun x => .name x.sig.name
  else if j - b.types.length < syn.registry.length then some (.privCtor (j - b.types.length) c) else none

def GenRestoreOK (rows₀ : List Row) (b : BlockDecl) (syn : BlockSyn b) (rs : List Row) : Prop :=
  let blockLevels := syn.universes.map ULevel.param
  let recLevels := syn.recUniverses.map ULevel.param
  let memberHead : Nat → Option GenTerm := fun t => (famHead b syn t).map (.const · blockLevels)
  -- the constructor names of each entry's container, by a positive lookup
  ∃ ctorNames : Fin syn.registry.length → List Name,
    (∀ a, ∃ row ∈ rows₀, row.name = (syn.registry[a]).key.containerOcc ∧
      ∃ np ni rec refl nst all res idx,
        row.kind = .former np ni (ctorNames a) rec refl nst all res idx) ∧
    -- the generator's input
    (∀ j : Fin (memberCountT b syn.registry),
      some (syn.genSorts j).family = famHead b syn j.val ∧
      some (syn.genSorts j).recName = recHead b syn j.val ∧
      GenSortOfT (j.val == 0) syn.genP (syn.former j) (syn.genSorts j) ∧
      (syn.genSorts j).ctors.length = ctorsOfT syn.outss j.val ∧
      ∀ (c : Fin (ctorsOfT syn.outss j.val)) (gc : GenCtorT (memberCountT b syn.registry)),
        (syn.genSorts j).ctors[c.val]? = some gc →
        some gc.name = ctorHead b syn j.val c.val ∧
        GenCtorOfT syn.unaryGadgets syn.binaryGadgets syn.genP (syn.expandedRoot j c) memberHead
          (List.ofFn (syn.exits j c))
          (List.ofFn fun g => match syn.exits j c g with
            | .recursive t indices =>
                (memberHead (match t with | .inl s => s.val | .inr a => b.types.length + a.val)).map fun hd =>
                  recShapeT (syn.P.map OpenBinderT.toGen) (((syn.fields j c).take g.val).map OpenBinderT.toGen)
                    ((syn.args j c g).map OpenBinderT.toGen) hd (indices.map OpenTerm.toGen)
            | .ordinary => none)
          j.val gc) ∧
    GenInputWFT syn.genP syn.genSorts (fun j => syn.arity j.val) (fun j c g =>
      if hc : c.val < ctorsOfT syn.outss j.val then
        if hg : g.val < (syn.fields j ⟨c.val, hc⟩).length then
          match syn.exits j ⟨c.val, hc⟩ ⟨g.val, hg⟩ with
          | .recursive _ _ => some (syn.args j ⟨c.val, hc⟩ ⟨g.val, hg⟩).length
          | .ordinary => none
        else none
      else none) ∧
    -- generation, restoration, installation
    let M := restoreMaps b syn ctorNames
    ∃ pkg : List GeneratedMemberG,
      RestoreViewsT syn.registry.isEmpty syn.genP M.template M.recName M.ownerName M.ctorLabel
        (GenerateViewsT syn.genP syn.genSorts blockLevels recLevels syn.recUniverses syn.elim syn.kFlag) =
          some pkg ∧
      pkg.mapM GeneratedMemberG.toMemberT? = some syn.restored ∧
      InstalledPackageT rs b.types.length (totalCtorsT b) syn.restored
```

This is `genSortsOK`, `genWF`, `restoreMaps`, `restoredEq` and `installed` of the trunk's `BlockSyntax` (`T/Inductive/BlockSyntax.lean:423-461`). `GenSortOfT` is independent of `rows₀` (transporting directly under `OpenTerm.rename ν`), so the only reference to `rows₀` in `GenRestoreOK` is the positive lookup of each container's former row inside the cone, and `GenRestoreOK` meets conditions (a) and (b) of `blockLayoutPos_rows_rename`. Under a renaming, `RecStable ν rs` is what makes the two recursor name forms commute with `ν` (`.str T "rec"` and `.str T₀ s!"rec_{a + 1}"`).

Consequences the later sections use: the recursor rows of `rs` are `p + r` in number, named `.str (b.types[s]).sig.name "rec"` for `s < p` and `.str (b.types[0]).sig.name s!"rec_{a + 1}"` for `a < r`, which with the former rows' `nested = r` is exactly `IsGeneratedRecName` (`Model/Syntax.lean:170-174`); and `blockRowNames b syn` (1.3.3) is the former names, the constructor names, and these.

#### 1.3.5 The block and the role map

Nothing of this subsection exists as Lean on the trunk: there the block and its well-formedness are fields of the evidence a caller supplies (`T/Block.lean:419`). The construction is that of [inductive-theory.md](inductive-theory.md) sections 3, 5.2 and 7, written out in full below so the worker transcribes it directly. Fix `P : Pred`, a safe block `b : BlockDecl`, `syn : BlockSyn b`, and `bev : BlockEv P b syn`; write `p := b.types.length`, `r := syn.registry.length`, `ℓ₀ := syn.universes.length`.

**Pure head-substitution (`axMap`, `axMapCtx`).** Keeping the data translation pure (no typing proofs inside `blockOf`) cleanly separates construction from §3's soundness metatheorem: `axInst T e` in §3 is literally `axMap pre.sigs T.term e`. This generalizes `substFamAxM` (`L/Check/FamAxBridge.lean:276-312`, *read*) from `.there η₀` to an arbitrary signature prefix `pre : ζ₀ ⟶ ζ₁`.

```lean
/-- Structural translation of an expression from `famAxSigs ζ₀ ℓ₀ k` into `ζ₁`, mapping each
predecessor head along `pre : ζ₀ ⟶ ζ₁` and each family axiom `j` at universe arguments `ls` to
`(target j ls).wkClosed`. -/
def axMap {ζ₀ ζ₁ : Sigs} {ℓ₀ k : Nat} (pre : ζ₀ ⟶ ζ₁)
    (target : Fin k → {ℓ : Nat} → (Fin ℓ₀ → Level ℓ) → Expr ζ₁ ℓ 0)
    {ℓ : Nat} : {n : Nat} → Expr (famAxSigs ζ₀ ℓ₀ k) ℓ n → Expr ζ₁ ℓ n
  | _, .var v => .var v
  | _, .sort l => .sort l
  | _, .const (kind := _) (nlevels := _) η ls =>
    match classifyFamAxHead ζ₀ ℓ₀ k η with
    | .base η₀ => .const (η₀.map pre) ls
    | .fam j => (target j ls).wkClosed
  | _, .ind η s ls ps is =>
    let η₀ := (unstepFamAxHead (by intro h; cases h) η).1
    .ind (η₀.map pre) s ls (fun p => axMap pre target (ps p)) (fun i => axMap pre target (is i))
  | _, .ctor η s c ls ps fds recFds =>
    let η₀ := (unstepFamAxHead (by intro h; cases h) η).1
    .ctor (η₀.map pre) s c ls (fun p => axMap pre target (ps p))
      (fun f => axMap pre target (fds f)) (fun r => axMap pre target (recFds r))
  | _, .recr η s ls l ps ms mins is maj =>
    let η₀ := (unstepFamAxHead (by intro h; cases h) η).1
    .recr (η₀.map pre) s ls l (fun p => axMap pre target (ps p))
      (fun t => axMap pre target (ms t)) (fun t c => axMap pre target (mins t c))
      (fun i => axMap pre target (is i)) (axMap pre target maj)
  | _, .quot η l α r =>
    let η₀ := (unstepFamAxHead (by intro h; cases h) η).1
    .quot (η₀.map pre) l (axMap pre target α) (axMap pre target r)
  | _, .quotMk η l α r a =>
    let η₀ := (unstepFamAxHead (by intro h; cases h) η).1
    .quotMk (η₀.map pre) l (axMap pre target α) (axMap pre target r) (axMap pre target a)
  | _, .quotLift η l₁ l₂ α r β f h a =>
    let η₀ := (unstepFamAxHead (by intro h; cases h) η).1
    .quotLift (η₀.map pre) l₁ l₂ (axMap pre target α) (axMap pre target r)
      (axMap pre target β) (axMap pre target f) (axMap pre target h) (axMap pre target a)
  | _, .quotInd η l α r β f a =>
    let η₀ := (unstepFamAxHead (by intro h; cases h) η).1
    .quotInd (η₀.map pre) l (axMap pre target α) (axMap pre target r)
      (axMap pre target β) (axMap pre target f) (axMap pre target a)
  | _, .app f a => .app (axMap pre target f) (axMap pre target a)
  | _, .lam t b => .lam (axMap pre target t) (axMap pre target b)
  | _, .forallE t b => .forallE (axMap pre target t) (axMap pre target b)
  | _, .letE t v b => .letE (axMap pre target t) (axMap pre target v) (axMap pre target b)

def axMapCtx {ζ₀ ζ₁ : Sigs} {ℓ₀ k : Nat} (pre : ζ₀ ⟶ ζ₁)
    (target : Fin k → {ℓ : Nat} → (Fin ℓ₀ → Level ℓ) → Expr ζ₁ ℓ 0)
    {ℓ a b : Nat} (Δ : Ctx (famAxSigs ζ₀ ℓ₀ k) ℓ a b) : Ctx ζ₁ ℓ a b :=
  Tele.map (fun _ e => axMap pre target e) Δ

theorem axMap_noSelfCtorRecr {ζ₀ : Sigs} {ι : IndSig} {ℓ₀ k : Nat}
    (target : Fin k → {ℓ : Nat} → (Fin ℓ₀ → Level ℓ) → Expr (ζ₀.snoc (.inductive ι)) ℓ 0)
    (ht : ∀ j {ℓ} ls, (target j ls).NoSelfCtorRecr)
    {ℓ n : Nat} (e : Expr (famAxSigs ζ₀ ℓ₀ k) ℓ n) :
    (axMap (.step .refl) target e).NoSelfCtorRecr := ...   -- structural induction on `e`; `.ctor`/`.recr` heads are `.there _`

theorem axMapCtx_noSelfCtorRecr {ζ₀ : Sigs} {ι : IndSig} {ℓ₀ k : Nat}
    (target : Fin k → {ℓ : Nat} → (Fin ℓ₀ → Level ℓ) → Expr (ζ₀.snoc (.inductive ι)) ℓ 0)
    (ht : ∀ j {ℓ} ls, (target j ls).NoSelfCtorRecr)
    {ℓ a b : Nat} (Δ : Ctx (famAxSigs ζ₀ ℓ₀ k) ℓ a b) :
    (axMapCtx (.step .refl) target Δ).Forall fun _ t => t.NoSelfCtorRecr := ...   -- induction on `Δ`

-- Both transport lemmas are in theory/Model/Inductive/AxInst.lean.
theorem Expr.NoSelfCtorRecr.map_step {ζ : Sigs} {ι : IndSig} {ℓ n : Nat} (e : Expr ζ ℓ n) :
    (e.map (.step (sig := .inductive ι) .refl)).NoSelfCtorRecr := ...   -- 1-line induction on `e` (every head is `.there _`)

theorem Ctx.noSelfCtorRecr_renameN {ζ : Sigs} {ι : IndSig} {ℓ m n k : Nat} (ρ : Ren m n)
    {Δ : Ctx (ζ.snoc (.inductive ι)) ℓ m (m + k)}
    (h : Δ.Forall fun _ t => t.NoSelfCtorRecr) :
    (Ctx.renameN ρ Δ).Forall fun _ t => t.NoSelfCtorRecr := ...   -- 1-line induction on `k` using `Expr.NoSelfCtorRecr.rename`
```

**Stable field partition on `CtorEv`.** Everything in `blockSig`, `blockOf`, and `blockDecor` partitions a constructor's written fields directly from `bev.ctor j c` (the typed exits `ev.exit`), never duplicating work through `syn.exits`.

```lean
def toSortIdx (p r : Nat) (t : Fin (p + r)) : SortIdx p r :=
  if h : t.val < p then .inl ⟨t.val, h⟩
  else .inr ⟨t.val - p, by omega⟩

section CtorPartition
variable {ζ₀ : Sigs} {E₀ : Env ζ₀} {ℓ₀ p r : Nat}
  {fe : FormerEv E₀ ℓ₀ (p + r)} {j : Fin (p + r)}

def CtorEv.isRec (ev : CtorEv fe j) (g : Fin ev.nf) : Bool :=
  match ev.exit g with
  | .ordinary _ _ => false
  | .recursive _ _ _ _ _ _ => true

def CtorEv.ordFields (ev : CtorEv fe j) : List (Fin ev.nf) :=
  (List.finRange ev.nf).filter fun g => !ev.isRec g

def CtorEv.recFields (ev : CtorEv fe j) : List (Fin ev.nf) :=
  (List.finRange ev.nf).filter fun g => ev.isRec g

def CtorEv.ordBefore (ev : CtorEv fe j) (m : Nat) : List (Fin ev.nf) :=
  (List.finRange ev.nf).filter fun g => g.val < m && !ev.isRec g

def CtorEv.recBefore (ev : CtorEv fe j) (m : Nat) : List (Fin ev.nf) :=
  (List.finRange ev.nf).filter fun g => g.val < m && ev.isRec g

-- Standard list lemmas on `List.filter` of the strictly sorted `List.finRange ev.nf`:
theorem CtorEv.ordFields_add_recFields (ev : CtorEv fe j) :
    ev.ordFields.length + ev.recFields.length = ev.nf
theorem CtorEv.ordBefore_zero (ev : CtorEv fe j) : ev.ordBefore 0 = []
theorem CtorEv.ordBefore_full (ev : CtorEv fe j) : ev.ordBefore ev.nf = ev.ordFields
theorem CtorEv.ordBefore_succ (ev : CtorEv fe j) (g : Fin ev.nf) :
    (ev.ordBefore (g.val + 1)).length = (ev.ordBefore g.val).length + if ev.isRec g then 0 else 1
theorem CtorEv.ordBefore_le_ordFields (ev : CtorEv fe j) (m : Nat) :
    (ev.ordBefore m).length ≤ ev.ordFields.length
theorem CtorEv.ordBefore_lt_ordFields (ev : CtorEv fe j) (g : Fin ev.nf) (h : ev.isRec g = false) :
    (ev.ordBefore g.val).length < ev.ordFields.length
theorem CtorEv.recBefore_lt_recFields (ev : CtorEv fe j) (g : Fin ev.nf) (h : ev.isRec g = true) :
    (ev.recBefore g.val).length < ev.recFields.length
theorem CtorEv.ordFields_get_isRec (ev : CtorEv fe j) (f : Fin ev.ordFields.length) :
    ev.isRec ev.ordFields[f] = false
theorem CtorEv.recFields_get_isRec (ev : CtorEv fe j) (f : Fin ev.recFields.length) :
    ev.isRec ev.recFields[f] = true
theorem CtorEv.ordBefore_ordFields_get (ev : CtorEv fe j) (f : Fin ev.ordFields.length) :
    (ev.ordBefore ev.ordFields[f].val).length = f.val
theorem CtorEv.recBefore_recFields_get (ev : CtorEv fe j) (f : Fin ev.recFields.length) :
    (ev.recBefore ev.recFields[f].val).length = f.val
theorem CtorEv.ordFields_get_ordBefore (ev : CtorEv fe j) (g : Fin ev.nf) (h : ev.isRec g = false) :
    ev.ordFields[(ev.ordBefore g.val).length]'(ev.ordBefore_lt_ordFields g h) = g
theorem CtorEv.recFields_get_recBefore (ev : CtorEv fe j) (g : Fin ev.nf) (h : ev.isRec g = true) :
    ev.recFields[(ev.recBefore g.val).length]'(ev.recBefore_lt_recFields g h) = g

def CtorEv.ordVal (ev : CtorEv fe j) (f : Fin ev.ordFields.length) :
    Expr (famAxSigs ζ₀ ℓ₀ (p + r)) ℓ₀ (fe.np + ev.ordFields[f].val) :=
  match h : ev.exit ev.ordFields[f] with
  | .ordinary O _ => O
  | .recursive _ _ _ _ _ _ =>
      absurd (by simp [CtorEv.isRec, h]) (Bool.eq_false_iff.mp (ev.ordFields_get_isRec f))

/-- Data of a recursive field exit, unpacked in one match with no dependent casts. -/
structure RecExit (fe : FormerEv E₀ ℓ₀ (p + r)) (g : Nat) : Type where
  arity : Nat
  target : Fin (p + r)
  tele : Ctx (famAxSigs ζ₀ ℓ₀ (p + r)) ℓ₀ (fe.np + g) (fe.np + g + arity)
  idx : Fin (fe.nidx target) → Expr (famAxSigs ζ₀ ℓ₀ (p + r)) ℓ₀ (fe.np + g + arity)

def CtorEv.recExit (ev : CtorEv fe j) (f : Fin ev.recFields.length) :
    RecExit fe ev.recFields[f].val :=
  match h : ev.exit ev.recFields[f] with
  | .ordinary _ _ =>
      absurd (by simp [CtorEv.isRec, h]) (by rw [ev.recFields_get_isRec f]; decide)
  | .recursive arity Δ t κ _ _ => ⟨arity, t, Δ, κ⟩

abbrev CtorEv.recArity (ev : CtorEv fe j) (f : Fin ev.recFields.length) : Nat := (ev.recExit f).arity
abbrev CtorEv.recTargetFin (ev : CtorEv fe j) (f : Fin ev.recFields.length) : Fin (p + r) := (ev.recExit f).target
abbrev CtorEv.recTele (ev : CtorEv fe j) (f : Fin ev.recFields.length) := (ev.recExit f).tele
abbrev CtorEv.recIndices (ev : CtorEv fe j) (f : Fin ev.recFields.length) := (ev.recExit f).idx

/-- Stable partition permutation between written order (`ev.nf`) and positional order
(`ev.ordFields.length + ev.recFields.length`: ordinary fields first, recursive fields last). -/
def CtorEv.stablePerm (ev : CtorEv fe j) :
    Perm (ev.ordFields.length + ev.recFields.length) where
  toMeta i :=
    let g := i.cast ev.ordFields_add_recFields
    if h : ev.isRec g = false then
      (⟨(ev.ordBefore g.val).length, ev.ordBefore_lt_ordFields g h⟩ : Fin ev.ordFields.length).castAdd _
    else
      Fin.natAdd ev.ordFields.length
        ⟨(ev.recBefore g.val).length, ev.recBefore_lt_recFields g (Bool.eq_true_of_not_eq_false h)⟩
  toLean o :=
    if h : o.val < ev.ordFields.length then
      (ev.ordFields[o.val]'h).cast ev.ordFields_add_recFields.symm
    else
      (ev.recFields[o.val - ev.ordFields.length]'(by omega)).cast ev.ordFields_add_recFields.symm
  left_inv i := by
    let g := i.cast ev.ordFields_add_recFields
    by_cases h : ev.isRec g = false
    · have hlt := ev.ordBefore_lt_ordFields g h
      simp only [g, h, ↓reduceDIte, Fin.val_castAdd, hlt]
      exact Fin.ext (congrArg Fin.val (ev.ordFields_get_ordBefore g h))
    · have htr := Bool.eq_true_of_not_eq_false h
      have hge : ¬ (ev.ordFields.length + (ev.recBefore g.val).length < ev.ordFields.length) := by omega
      simp only [g, h, ↓reduceDIte, Fin.val_natAdd, hge, Nat.add_sub_cancel_left]
      exact Fin.ext (congrArg Fin.val (ev.recFields_get_recBefore g htr))
  right_inv o := by
    by_cases h : o.val < ev.ordFields.length
    · have his : ev.isRec (ev.ordFields[o.val]'h) = false := ev.ordFields_get_isRec ⟨o.val, h⟩
      simp only [h, ↓reduceDIte, Fin.cast_trans, Fin.cast_refl, his]
      exact Fin.ext (ev.ordBefore_ordFields_get ⟨o.val, h⟩)
    · have hlt : o.val - ev.ordFields.length < ev.recFields.length := by omega
      have his : ev.isRec (ev.recFields[o.val - ev.ordFields.length]'hlt) = true :=
        ev.recFields_get_isRec ⟨o.val - ev.ordFields.length, hlt⟩
      simp only [h, ↓reduceDIte, Fin.cast_trans, Fin.cast_refl, his, Bool.true_eq_false]
      exact Fin.ext (by
        have hpos := ev.recBefore_recFields_get ⟨o.val - ev.ordFields.length, hlt⟩
        simp only [Fin.val_natAdd]; omega)

end CtorPartition
```

**The signature (`blockSig`).** Using `b.types[s].ctors.length` for `nctors` and `(bev.entry a).J.nctors (bev.entry a).sort` for `auxNctors` (aligned to `syn.outss` via `bev.dims_prim_ctors` and `bev.dims_aux_ctors`) makes `AuxSort.{nctors_eq,ctorArity_eq}` hold by `rfl` and removes every `Option` fallback.

```lean
def blockSig (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn) : IndSig where
  nlevels := syn.universes.length
  nparams := bev.fe.np
  nsorts := b.types.length
  nnested := syn.registry.length
  nindices s := bev.fe.nidx (Fin.castAdd syn.registry.length s)
  nctors s := (b.types[s]).ctors.length
  ctors s c :=
    let ev := bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))
    { nfields := ev.ordFields.length
      nrecFields := ev.recFields.length
      recursiveArity f := ev.recArity f
      recursiveTarget f := toSortIdx b.types.length syn.registry.length (ev.recTargetFin f) }
  auxNindices a := bev.fe.nidx (Fin.natAdd b.types.length a)
  auxNctors a := (bev.entry a).J.nctors (bev.entry a).sort
  auxCtors a c :=
    let e := bev.entry a
    let ev := bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))
    let csig := e.J.ctors e.sort c
    { ctorNfields := csig.nfields
      ctorNrecFields := csig.nrecFields
      nIhs := ev.recFields.length
      ihFieldPos f :=
        ((bev.entryDecor a).ctorPerm (.inl e.sort) c).toMeta
          ((ev.recFields[f]).cast (bev.dims_aux_nf a c))
      ihArity f := ev.recArity f
      ihTarget f := toSortIdx b.types.length syn.registry.length (ev.recTargetFin f) }

theorem blockSig_allNindices_toSortIdx (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn) (t : Fin (b.types.length + syn.registry.length)) :
    (blockSig P b syn bev).allNindices (toSortIdx b.types.length syn.registry.length t) = bev.fe.nidx t := by
  unfold toSortIdx
  split
  · next h =>
    change bev.fe.nidx (Fin.castAdd _ ⟨t.val, h⟩) = bev.fe.nidx t
    congr 1
  · next h =>
    change bev.fe.nidx (Fin.natAdd _ ⟨t.val - b.types.length, _⟩) = bev.fe.nidx t
    congr 1; apply Fin.ext; simp; omega
```

**Collapse of a constructor context** (inductive-theory.md 5.2), reusing `Metalean.PUnit.{type,unit}` (`M/Checker/Value/Projection.lean:263-267`).

```lean
/-- The `PUnit` seed head inside `P.ζ`. -/
def punitHead (P : Pred) : Head P.ζ (.inductive PUnit.sig) :=
  Head.here.map P.pre.sigs

/-- Instance 2 head target: every family axiom `j` goes to the constant function into `PUnit`
at `fe.level`, over the parameter and index telescopes of `j`. -/
def collapseTerm (P : Pred) {ℓ₀ k : Nat} (fe : FormerEv P.E ℓ₀ k) (j : Fin k)
    {ℓ : Nat} (ls : Fin ℓ₀ → Level ℓ) : Expr P.ζ ℓ 0 :=
  ((fe.params ++ fe.indices j){ls}).lam (PUnit.type (punitHead P) (fe.level{ls}))

/-- Collapse substitution `σ m : Subst P.ζ ℓ₀ (fe.np + m) (fe.np + (ev.ordBefore m).length)`:
parameters map to themselves, ordinary fields to their collapsed variable, and recursive
field `g` to `(Δ' g).lam (PUnit.unit (punitHead P) fe.level)`. -/
def collapseSubst (P : Pred) {ℓ₀ p r : Nat} {fe : FormerEv P.E ℓ₀ (p + r)} {j : Fin (p + r)}
    (ev : CtorEv fe j) :
    (m : Nat) → (hm : m ≤ ev.nf) → Subst P.ζ ℓ₀ (fe.np + m) (fe.np + (ev.ordBefore m).length)
  | 0, _ => fun v => .var (Fin.cast (by simp [CtorEv.ordBefore_zero]) v)
  | m + 1, hm =>
    let g : Fin ev.nf := ⟨m, hm⟩
    let prev := collapseSubst P ev m (Nat.le_of_succ_le hm)
    match h : ev.exit g with
    | .ordinary _ _ =>
      have hlen : (ev.ordBefore (m + 1)).length = (ev.ordBefore m).length + 1 := by
        rw [ev.ordBefore_succ g]; simp [CtorEv.isRec, h]
      fun v =>
        if hv : v.val < fe.np + m then
          (prev ⟨v.val, hv⟩).rename (Fin.castLE (by omega))
        else
          .var ⟨fe.np + (ev.ordBefore m).length, by omega⟩
    | .recursive arity Δ _ _ _ _ =>
      have hlen : (ev.ordBefore (m + 1)).length = (ev.ordBefore m).length := by
        rw [ev.ordBefore_succ g]; simp [CtorEv.isRec, h]
      let Δ' : Ctx P.ζ ℓ₀ (fe.np + (ev.ordBefore m).length) (fe.np + (ev.ordBefore m).length + arity) :=
        Ctx.substN prev arity (axMapCtx (𝟙 P.ζ) (collapseTerm P fe) Δ)
      let u : Expr P.ζ ℓ₀ (fe.np + (ev.ordBefore (m + 1)).length) :=
        (Δ'.lam (PUnit.unit (punitHead P) fe.level)).rename (Fin.cast (by omega))
      fun v =>
        if hv : v.val < fe.np + m then
          (prev ⟨v.val, hv⟩).rename (Fin.cast (by omega))
        else
          u

def collapseExpr (P : Pred) {ℓ₀ p r : Nat} {fe : FormerEv P.E ℓ₀ (p + r)} {j : Fin (p + r)}
    (ev : CtorEv fe j) (m : Nat) (hm : m ≤ ev.nf)
    (e : Expr (famAxSigs P.ζ ℓ₀ (p + r)) ℓ₀ (fe.np + m)) :
    Expr P.ζ ℓ₀ (fe.np + (ev.ordBefore m).length) :=
  (axMap (𝟙 P.ζ) (collapseTerm P fe) e).subst (collapseSubst P ev m hm)

def collapseTele (P : Pred) {ℓ₀ p r : Nat} {fe : FormerEv P.E ℓ₀ (p + r)} {j : Fin (p + r)}
    (ev : CtorEv fe j) (m : Nat) (hm : m ≤ ev.nf) {k : Nat}
    (Δ : Ctx (famAxSigs P.ζ ℓ₀ (p + r)) ℓ₀ (fe.np + m) (fe.np + m + k)) :
    Ctx P.ζ ℓ₀ (fe.np + (ev.ordBefore m).length) (fe.np + (ev.ordBefore m).length + k) :=
  Ctx.substN (collapseSubst P ev m hm) k (axMapCtx (𝟙 P.ζ) (collapseTerm P fe) Δ)
```

**Stage maps without `blockOf` (IT 7.1).** `primTerm` and `extAuxTerm` depend only on `bev` and `blockSig`, so `blockOf` can use them without circularity; `famIndTerm_eq_primTerm` and `famAuxTerm_eq_extAuxTerm` then identify them with `FamAxBridge`'s `famIndTerm` and `famAuxTerm`.

```lean
/-- Primary stage term of sort `s` at universe arguments `ls`, written without `blockOf`. -/
def primTerm (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (s : Fin b.types.length) {ℓ : Nat} (ls : Fin syn.universes.length → Level ℓ) :
    Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) ℓ 0 :=
  let ι := blockSig P b syn bev
  (((bev.fe.params ++ bev.fe.indices (Fin.castAdd syn.registry.length s)){ls}).map (.step .refl)).lam
    (.ind .here s ls
      (fun q : Fin ι.nparams => .var ⟨q.val, by omega⟩)
      (fun i : Fin (ι.nindices s) => .var ⟨ι.nparams + i.val, by omega⟩))

/-- Public family-axiom translation (`k = p`) into `P.ζ.snoc (.inductive (blockSig ...))`. -/
def primMap (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {ℓ n : Nat} (e : Expr (famAxSigs P.ζ syn.universes.length b.types.length) ℓ n) :
    Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) ℓ n :=
  axMap (.step .refl) (primTerm P b syn bev) e

def primMapCtx (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {ℓ m n : Nat} (Δ : Ctx (famAxSigs P.ζ syn.universes.length b.types.length) ℓ m n) :
    Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) ℓ m n :=
  axMapCtx (.step .refl) (primTerm P b syn bev) Δ

/-- Container parameter arguments for auxiliary sort `a`, written without `blockOf`. -/
def auxParams (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (a : Fin syn.registry.length) (q : Fin (bev.entry a).J.nparams) :
    Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length bev.fe.np :=
  primMap P b syn bev ((bev.entry a).d q)

/-- Auxiliary stage term of entry `a` at universe arguments `ls`, written without `blockOf`. -/
def extAuxTerm (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (a : Fin syn.registry.length) {ℓ : Nat} (ls : Fin syn.universes.length → Level ℓ) :
    Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) ℓ 0 :=
  let ι := blockSig P b syn bev
  let e := bev.entry a
  (((bev.fe.params ++ bev.fe.indices (Fin.natAdd b.types.length a)){ls}).map (.step .refl)).lam
    (.ind (.there e.η) e.sort (fun k => (e.us k){ls})
      (fun q => ((auxParams P b syn bev a q){ls}).subst
        (fun p : Fin ι.nparams => .var ⟨p.val, by omega⟩))
      (fun i => .var ⟨ι.nparams + (i.cast e.nidx_eq).val, by omega⟩))

/-- Expanded stage term of member `j : Fin (p + r)` at universe arguments `ls`. -/
def extTerm (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (j : Fin (b.types.length + syn.registry.length))
    {ℓ : Nat} (ls : Fin syn.universes.length → Level ℓ) :
    Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) ℓ 0 :=
  match toSortIdx b.types.length syn.registry.length j with
  | .inl s => primTerm P b syn bev s ls
  | .inr a => extAuxTerm P b syn bev a ls

/-- Expanded family-axiom translation (`k = p + r`) into `P.ζ.snoc (.inductive (blockSig ...))`. -/
def extMap (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {ℓ n : Nat} (e : Expr (famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length)) ℓ n) :
    Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) ℓ n :=
  axMap (.step .refl) (extTerm P b syn bev) e

def extMapCtx (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {ℓ m n : Nat} (Δ : Ctx (famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length)) ℓ m n) :
    Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) ℓ m n :=
  axMapCtx (.step .refl) (extTerm P b syn bev) Δ

theorem primTerm_noSelf (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (s : Fin b.types.length) {ℓ : Nat} (ls : Fin syn.universes.length → Level ℓ) :
    (primTerm P b syn bev s ls).NoSelfCtorRecr := ...   -- telescope is `.map (.step .refl)`; body is `.ind .here` on `.var`s

theorem extTerm_noSelf (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (j : Fin (b.types.length + syn.registry.length)) {ℓ : Nat} (ls : Fin syn.universes.length → Level ℓ) :
    (extTerm P b syn bev j ls).NoSelfCtorRecr := ...   -- `.inl`: `primTerm_noSelf`; `.inr`: `.ind (.there _)` with `auxParams` via `axMap_noSelfCtorRecr`
```

**The block (`blockOf`).** Two context renamings close the exact index arithmetic:
- In `Ctor.recursive f`, `collapseTele` lands at base `fe.np + (ev.ordBefore g.val).length`; `Ctx.renameN (Fin.castLE hbase)` (`M/Typing/NestedSupported.lean:388`) base-weakens it to `fe.np + ev.ordFields.length`, and `((collapseSubst ...).liftN arity)` followed by `(Fin.castLE hbase).liftN arity` does the same for `ev.recIndices f`.
- In `AuxCtor.{ihTele,ihIndices}`, `extMap` / `extMapCtx` lands in written prefix `fe.np + g.val`; `auxToPosRen` weakens to `fe.np + k` and applies the container constructor's `Perm.invRen` (`M/Checker/Value/PartialHead.lean:274`, written → positional) in a single pure renaming (no substitution needed).

```lean
/-- Pure renaming from written prefix `a + g` into the container constructor's positional context
`a + nfields + nrecFields` via `Perm.invRen` (`M/Checker/Value/PartialHead.lean:274`). -/
def auxToPosRen {a k g n₁ n₂ : Nat} (hg : g ≤ k) (hkn : a + k = n₁ + n₂) (perm : Perm k) :
    Ren (a + g) (n₁ + n₂) :=
  fun v => Fin.cast hkn (perm.invRen (a := a) (v.castLE (by omega)))

def blockOf (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn) :
    Inductive P.ζ (blockSig P b syn bev) where
  params := bev.fe.params
  indices s := bev.fe.indices (Fin.castAdd syn.registry.length s)
  level := bev.fe.level
  ctors s c :=
    let ev := bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))
    { ordinary f :=
        let g := ev.ordFields[f]
        { type := (collapseExpr P ev g.val g.isLt.le (ev.ordVal f)).rename
                    (Fin.cast (by rw [ev.ordBefore_ordFields_get f]))
          level := ev.u g }
      recursive f :=
        let g := ev.recFields[f]
        let arity := ev.recArity f
        have hbase : bev.fe.np + (ev.ordBefore g.val).length ≤ bev.fe.np + ev.ordFields.length :=
          Nat.add_le_add_left (ev.ordBefore_le_ordFields g.val) _
        { tele := Ctx.renameN (Fin.castLE hbase) (collapseTele P ev g.val g.isLt.le (ev.recTele f))
          indices i :=
            let κ_i := ev.recIndices f (i.cast (blockSig_allNindices_toSortIdx P b syn bev _))
            (((axMap (𝟙 P.ζ) (collapseTerm P bev.fe) κ_i).subst
                ((collapseSubst P ev g.val g.isLt.le).liftN arity)).rename
              ((Fin.castLE hbase).liftN arity)).map (.step .refl)
          indices_noSelf i := Expr.NoSelfCtorRecr.map_step _ }
      targetIndices i :=
        (collapseExpr P ev ev.nf le_rfl (ev.is i)).rename
          (Fin.cast (by rw [ev.ordBefore_full])) }
  auxSorts a :=
    let e := bev.entry a
    { containerSig := e.J
      head := e.η
      sort := e.sort
      nindices_eq := e.nidx_eq
      nctors_eq := rfl
      ctorArity_eq _ := ⟨rfl, rfl⟩
      levels := e.us
      params q := auxParams P b syn bev a q
      params_noSelf q := axMap_noSelfCtorRecr _ (primTerm_noSelf P b syn bev) _
      ctors c :=
        let ev := bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))
        let perm := (bev.entryDecor a).ctorPerm (.inl e.sort) c
        { ihTele f :=
            let g := ev.recFields[f]
            let ρ := auxToPosRen (a := bev.fe.np)
              (hg := by rw [← bev.dims_aux_nf a c]; exact g.isLt.le)
              (hkn := (Nat.add_assoc _ _ _).symm) perm
            Ctx.renameN ρ (extMapCtx P b syn bev (ev.recTele f))
          ihIndices f i :=
            let g := ev.recFields[f]
            let ρ := auxToPosRen (a := bev.fe.np)
              (hg := by rw [← bev.dims_aux_nf a c]; exact g.isLt.le)
              (hkn := (Nat.add_assoc _ _ _).symm) perm
            let κ_i := ev.recIndices f (i.cast (blockSig_allNindices_toSortIdx P b syn bev _))
            (extMap P b syn bev κ_i).rename (ρ.liftN (ev.recArity f))
          ihTele_noSelf f :=
            Ctx.noSelfCtorRecr_renameN _ (axMapCtx_noSelfCtorRecr _ (extTerm_noSelf P b syn bev) _)
          ihIndices_noSelf f i :=
            Expr.NoSelfCtorRecr.rename _ (axMap_noSelfCtorRecr _ (extTerm_noSelf P b syn bev) _) } }

theorem famIndTerm_eq_primTerm (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (s : Fin b.types.length) {ℓ : Nat} (ls : Fin syn.universes.length → Level ℓ) :
    famIndTerm P.E (blockOf P b syn bev) s ls = primTerm P b syn bev s ls := ...   -- by unfolding `famIndTerm` and `indHeadSpec` (IT 7.1)

theorem famAuxTerm_eq_extAuxTerm (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (a : Fin syn.registry.length) {ℓ : Nat} (ls : Fin syn.universes.length → Level ℓ) :
    famAuxTerm P.E (blockOf P b syn bev) (fun a => bev.fe.indices (Fin.natAdd b.types.length a)) a ls =
      extAuxTerm P b syn bev a ls := ...   -- `sortType_inr` + `auxParams_here_var` (`L/Check/FamAxBridge.lean:2923`)
```

**The decoration (`blockDecor`).** For primary constructors `(.inl s, c)`, `WrittenCtorTeleT` (`Model/Pred.lean:100-110`, used by `RowReadsT` at `:171-176`) requires the exact syntactic equation `ty = (Pw ++ dec.srcFields (.inl s) c).pi w` against the submitted constructor row's public reading (`PubCtorEv.ty_shape`, `T/Inductive/Evidence.lean:126-127`, and `SupportEv.domW_ren`), so `srcFields (.inl s) c` is `primMapCtx` of `(bev.pubCtor s c).W` (not `ev.Φ`). For auxiliary constructors `(.inr a, c)`, `srcFields (.inr a) c` is written directly in the exact shape `RowReadsT` states (`Model/Pred.lean:219-226`) using `blockOf`'s `auxParams`/`auxLevels` and `dec_aux := (bev.entryDecor a).map (Env.Prefix.step .refl)`, making that clause hold by `rfl` once `ρ'.indDecor (.there e.η)` is unfolded; `blockDecor_srcFields_inr_eq` records its simplification to `auxParams` via `Ctx.map_instL`, `Level.inst_param`, and `auxParams_here_var`.

```lean
def blockDecor (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn) :
    IndBlockDecor (P.E.snoc (.inductive (blockOf P b syn bev))) .here where
  ctorPerm
    | .inl s, c =>
        (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).stablePerm
    | .inr a, c =>
        (bev.entryDecor a).ctorPerm (.inl (bev.entry a).sort) c
  srcFields
    | .inl s, c =>
        let ev := bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))
        (primMapCtx P b syn bev (bev.pubCtor s c).W).castEnd
          (by rw [bev.nf_eq s c, ← ev.ordFields_add_recFields])
    | .inr a, c =>
        let I := blockOf P b syn bev
        let e := bev.entry a
        let dec_aux := (bev.entryDecor a).map (Env.Prefix.step (entry := .inductive I) .refl)
        Ctx.substN (((P.E.snoc (.inductive I)).get .here).block.auxParams .here a Level.param .var)
          (e.J.allCtorArity (.inl e.sort) c)
          ((dec_aux.srcFields (.inl e.sort) c){((P.E.snoc (.inductive I)).get .here).block.auxLevels a Level.param})
  onlyProp := syn.onlyProp

theorem blockDecor_srcFields_inr_eq (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (a : Fin syn.registry.length) (c : Fin ((bev.entry a).J.nctors (bev.entry a).sort)) :
    (blockDecor P b syn bev).srcFields (.inr a) c =
      Ctx.substN (auxParams P b syn bev a) ((bev.entry a).J.allCtorArity (.inl (bev.entry a).sort) c)
        ((((bev.entryDecor a).srcFields (.inl (bev.entry a).sort) c){(bev.entry a).us}).map (.step .refl)) := ...
  -- by `Ctx.map_instL`, `Level.inst_param` (`auxLevels`), and `auxParams_here_var` (`L/Check/FamAxBridge.lean:2923`)
```

**The role map (`Roles.snocInd`, `blockCoords`, `blockBind`).** `Roles.snocInd` mirrors `Roles.snocConst` (`Model/Const.lean:62-121`, *read*), using the same `roleCoord_entryIndex_map`, `roleCoord_entryIndex_lt`, `roleCoord_map_step_inj`, `head_position_lt`, and `sigsPrefix_eq` lemmas. `blockCoords` pairs each block row name in layout order with its `RoleCoord` (formers, constructors in family-major order, primary recursors, auxiliary recursors), and `blockBind` looks up in `blockCoords`; because `blockCoords.map Prod.snd` is `Nodup` and `blockCoords.map Prod.fst = blockRowNames b syn`, all three side obligations (`blockBind_here`, `blockBind_inj`, `blockBind_fresh`) hold from `bev` alone.

```lean
/-- Extend `ρ` along `Env.Prefix.step .refl` for a new inductive entry whose rows `bind` names. -/
def Roles.snocInd {ζ : Sigs} {E : Env ζ} {pre : Env.Prefix punitEnv E} (ρ : Roles E pre) {ι : IndSig}
    (I : Inductive ζ ι) (decor : IndBlockDecor (E.snoc (.inductive I)) .here)
    (bind : Name → Option (RoleCoord (ζ := ζ.snoc (.inductive ι))))
    (hhere : ∀ n rc, bind n = some rc →
      rc.entryIndex = (Head.here : Head (ζ.snoc (.inductive ι)) (.inductive ι)).position)
    (hinj : ∀ n₁ n₂ rc, bind n₁ = some rc → bind n₂ = some rc → n₁ = n₂)
    (hfresh : ∀ n, (bind n).isSome → ρ.coord n = none) :
    Roles (E.snoc (.inductive I)) pre.step where
  coord n := (bind n).orElse fun _ => (ρ.coord n).map (RoleCoord.map (.step .refl))
  indDecor := fun η => match η with
    | .here => some decor
    | .there η₀ => (ρ.indDecor η₀).map (IndBlockDecor.map (Env.Prefix.step .refl))
  coordInj := by
    intro n₁ n₂ rc h₁ h₂
    cases hb₁ : bind n₁ <;> cases hb₂ : bind n₂ <;> simp only [hb₁, hb₂, Option.orElse] at h₁ h₂
    · obtain ⟨rc₁, hrc₁, rfl⟩ := Option.map_eq_some_iff.mp h₁
      obtain ⟨rc₂, hrc₂, heq⟩ := Option.map_eq_some_iff.mp h₂
      exact ρ.coordInj n₁ n₂ rc₁ hrc₁ (roleCoord_map_step_inj heq.symm ▸ hrc₂)
    · obtain ⟨rc₁, _, hrc₁⟩ := Option.map_eq_some_iff.mp h₁
      cases h₂
      have hidx := (hhere n₂ _ hb₂).symm.trans (congrArg RoleCoord.entryIndex hrc₁.symm)
      rw [roleCoord_entryIndex_map] at hidx
      exact absurd hidx (Nat.ne_of_gt (roleCoord_entryIndex_lt rc₁))
    · obtain ⟨rc₂, _, hrc₂⟩ := Option.map_eq_some_iff.mp h₂
      cases h₁
      have hidx := (hhere n₁ _ hb₁).symm.trans (congrArg RoleCoord.entryIndex hrc₂.symm)
      rw [roleCoord_entryIndex_map] at hidx
      exact absurd hidx (Nat.ne_of_gt (roleCoord_entryIndex_lt rc₂))
    · cases h₁; cases h₂
      exact hinj n₁ n₂ _ hb₁ hb₂
  seedPriv := by
    intro n rc h
    have hseed : ((Head.here : Head punitSigs (.inductive PUnit.sig)).map
        (Env.Prefix.step pre (entry := .inductive I)).sigs).position =
        ((Head.here : Head punitSigs (.inductive PUnit.sig)).map pre.sigs).position := rfl
    rw [hseed]
    cases hb : bind n <;> simp only [hb, Option.orElse] at h
    · obtain ⟨rc₀, hrc₀, rfl⟩ := Option.map_eq_some_iff.mp h
      rw [roleCoord_entryIndex_map]
      exact ρ.seedPriv n rc₀ hrc₀
    · cases h
      rw [hhere n _ hb]
      exact Nat.ne_of_gt (head_position_lt (Head.here.map pre.sigs))

theorem Roles.snocInd_extends {ζ : Sigs} {E : Env ζ} {pre : Env.Prefix punitEnv E}
    (ρ : Roles E pre) {ι : IndSig} (I : Inductive ζ ι)
    (decor : IndBlockDecor (E.snoc (.inductive I)) .here)
    (bind : Name → Option (RoleCoord (ζ := ζ.snoc (.inductive ι))))
    (hhere hinj hfresh) :
    Roles.Extends ρ (ρ.snocInd I decor bind hhere hinj hfresh) (Env.Prefix.step .refl) where
  pre_sigs := sigsPrefix_eq _ _
  coord_mono n rc₀ hrc₀ := by
    have hnone : bind n = none := by
      cases hb : bind n with
      | none => rfl
      | some rc =>
        have := hfresh n (by simp [hb])
        rw [this] at hrc₀; cases hrc₀
    simp [Roles.snocInd, hnone, hrc₀]
  indDecor_mono η d hd := by
    change Option.map (IndBlockDecor.map (Env.Prefix.step .refl)) (ρ.indDecor η) = _
    simp [hd]

/-- `(name, coord)` list in layout order: formers, constructors in family-major order, primary
recursors, auxiliary recursors. Its first projection is `blockRowNames b syn`. -/
def blockCoords (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn) :
    List (Name × RoleCoord (ζ := P.ζ.snoc (.inductive (blockSig P b syn bev)))) :=
  let formers := List.ofFn fun s : Fin b.types.length =>
    ((b.types[s]).sig.name, RoleCoord.ind .here s)
  let ctors := (List.finRange b.types.length).flatMap fun s =>
    List.ofFn fun c : Fin ((b.types[s]).ctors.length) =>
      (((b.types[s]).ctors[c]).sig.name, RoleCoord.ctor .here s c)
  let primRecs := List.ofFn fun s : Fin b.types.length =>
    (Name.str (b.types[s]).sig.name "rec", RoleCoord.recr .here (.inl s))
  let auxRecs := match b.types[0]? with
    | some t0 => List.ofFn fun a : Fin syn.registry.length =>
        (Name.str t0.sig.name s!"rec_{a.val + 1}", RoleCoord.recr .here (.inr a))
    | none => []
  formers ++ ctors ++ primRecs ++ auxRecs

def blockBind (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (n : Name) : Option (RoleCoord (ζ := P.ζ.snoc (.inductive (blockSig P b syn bev)))) :=
  (blockCoords P b syn bev).lookup n

theorem blockBind_here (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn) :
    ∀ n rc, blockBind P b syn bev n = some rc →
      rc.entryIndex = (Head.here : Head (P.ζ.snoc (.inductive (blockSig P b syn bev)))
        (.inductive (blockSig P b syn bev))).position := ...
  -- every entry of `blockCoords` is `.ind .here _`, `.ctor .here _ _`, or `.recr .here _`

theorem blockBind_inj (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn) :
    ∀ n₁ n₂ rc, blockBind P b syn bev n₁ = some rc → blockBind P b syn bev n₂ = some rc → n₁ = n₂ := ...
  -- `(blockCoords P b syn bev).map Prod.snd` is `Nodup` (disjoint constructors, injective indices),
  -- so `(n₁, rc) ∈ blockCoords` and `(n₂, rc) ∈ blockCoords` force `n₁ = n₂`

theorem blockBind_fresh (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn) :
    ∀ n, (blockBind P b syn bev n).isSome → P.ρ.coord n = none := ...
  -- `n ∈ (blockCoords ...).map Prod.fst = blockRowNames b syn` → `n ∉ P.rows.map (·.name)` by
  -- `bev.names_fresh` → `P.ρ.coord n = none` by `P.denotes.dom`
```

Everything in §1.3.5 above is fixed down to its exact Lean definitions; only the short routine list lemmas on `List.filter` of `List.finRange`, `NoSelfCtorRecr` preservation under `axMap`/`rename`/`.map (.step .refl)`, `famAuxTerm_eq_extAuxTerm`, and the three `blockBind_*` proofs remain to be filled in by the worker during transcription.

## 2. The block's checks as judgments

Each row is one item of `BlockEv`, with the stage of `check_block` that establishes it and the world of IT 2 it is a judgment of. Stage references are *signed* (IT 6, at `574a24aeff`) except where a line at `fd7185ea7f` is given.

| Item | Judgment | World | Kernel stage |
|---|---|---|---|
| Formers (`FormerEv`) | each written former type typed; convertible to `(params ++ indices s).pi (.sort level)`; `TeleWF` of the parameter and index telescopes | predecessor | former phase, IT 6.1 |
| Auxiliary formers | the same for each registry entry's former; the container's level at the entry's universes equals `level` | predecessor | `check_formers_and_domains`, `check_container_levels` (`inductive.rs:3084-3116`, *read*), IT 6.3 |
| Occurrences (`EntryEv`) | each saved nested occurrence, the container applied to its parameter readings, typed | public family-axiom world | `check_occurrences` (`inductive.rs:2816`, called at `:3793`; *read* as header and call), IT 6.2 |
| Public constructors (`PubCtorEv`) | each original constructor type typed | public family-axiom world | `check_original_ctors` (`inductive.rs:3791`, *read* as call), IT 6.2 |
| Expanded constructors (`CtorEv`, `ExitEv`) | per field: typed at a sort `u g` with `level = 0 ∨ u g ≤ level`; converted to a clean type (ordinary exit) or to `(Δ g).pi (F (t g) P (κ g))` with `TeleWF` of `Δ g` (recursive exit); the return application typed | expanded family-axiom world | constructor phase of the auxiliary block, IT 6.4 |
| Elimination | the choice, with the per-field disjunction in the one-constructor case | syntactic | IT 6.5 |
| Generation | installed recursor types and rules equal `GenerateViews`' output | syntactic, in `BlockLayoutPos` | IT 6.5 |
| Reserved names | the canonical shapes for a block named as one | syntactic, in `BlockRows` (`ReservedOK`) | `builtins::validate`, IT 6.6 |
| Uniform occurrences | every occurrence of a member of the block in an original constructor type, parameters of nested occurrences included, is applied to the block's universe parameters and to its parameter variables | syntactic | `uniform` (`inductive.rs:337-397`, called on every constructor type at `:993`; *read*) |
| Group order | a position on the groups of ordinary containers such that a group comes after every other such group its auxiliaries' constructors mention, and no own-prefix parameter (`has_own_prefix = false`); supplies the zero-level rank when all containers are ordinary (N7a) | syntactic | `group_order` (`inductive.rs:2669-2766`, *read*) |
| Zero check | for a block with nested occurrences whose level is not found positive (`!positive`) **and** at least one of whose containers is itself nested (`∃ a ∈ reg, container(a).nested > 0`): the templates, families, matched mentions and group order of 0.3 (R1 to R4); supplies the zero-level rank in that case (N7b) | syntactic | `check_zero_rank` / `check_zero_rank_inner` (`inductive.rs:2488-2663, 3370-3567`, called at `:3784`; *read*) |

The last three rows are not in the signed plan. They are part of `BlockLayoutPos` and are used only by the support half (section 5 and 0.3). The group partition and the zero check carry the further clauses of [layout.md](stateful-layer-m1c/layout.md): groups are whole, and a group's template is read from its container's rows.

### 2.1 Layout clauses that describe what the kernel constructs

`BlockRows` is a hypothesis of the model's step, so milestone 3 owes each of its clauses for every block the kernel accepts. Four clauses are not checks the kernel makes on its input but properties of terms it builds or of the witness `syn`; the table gives the code that makes each hold and what milestone 3 proves from it. Lean lines are at `origin/model-m1c` `d219be0e14`; Rust lines are at `fd7185ea7f`, *read* unless marked.

| Clause | Lean | Kernel code | What milestone 3 proves |
|---|---|---|---|
| The auxiliary former is the container member's type, at the occurrence's levels and parameters, bound over the block's parameters | `BlockLayoutPos`, `Layout.lean:384-395` | `Nested::add_auxiliary` (`inductive.rs:3036`): `copy_levels` of the member's type (`:42`, refusing a level count that differs at `:73`), `instantiate_params`, which strips a syntactic `Pi` per parameter and refuses anything else (`:2882-2890`), then `bind` over the block's parameters (`:2867`); the index count is the member's | the term `add_auxiliary` returns reads as `syn.former (Fin.natAdd b.types.length a)`, and the three `DExpr` operations describe those three calls |
| The ids of an opened constructor's parameters and fields are distinct | `OpenedCtorT`, `Layout.lean:184` | `Checker::local` (`check.rs:247-248`) takes the index `Engine::push_local` returns, the length of the local context before the push (`nbe.rs:1997-2002`) | the ids the kernel opens one constructor with are pairwise distinct |
| Primary former types, opened constructor domains and return terms have no loose bound variables | Clause 4 of `BlockLayoutPos` for primary formers and public constructors, and `OpenedCtorT` for expanded constructors | `check_ctor` (`inductive.rs:1542`, `ck.infer_sort(c.d.ty, true)?`, called for expanded/auxiliary constructors via `check_ctors` at `:1264` and for public constructors via `check_original_ctors` at `:2860`) and `check_type_formers` (`:1400`) both use `infer` (`nbe.rs:5308-5310`). A loose index fails the lookup through `Engine::lookup` (`nbe.rs:2080-2085`) and `View::lookup` (`nbe.rs:1505-1510`). Opening a binder substitutes a local with `ClosedAt 0` | S2 gives `ClosedAt 0` for each primary former type. Opening an accepted constructor type preserves `ClosedAt 0` for each domain and the return term. The constructor clause is needed because `root = bindRaw params (bindRaw fields ret)` alone also holds of pieces that refer to each other by raw bound variables |
| An installed recursor's type and rule right-hand sides mention only the row's universe parameters | `InstalledPackageT`, `Generate.lean:313, 317` | `verify_rec` (`inductive.rs:2178`): when the supplied parameter names differ from the generated ones, `params_within` on the type and every rule (`:2199-2204`); when they are the same, `instantiate_levels` returns its argument for the identity substitution (`term.rs:406-410`) and `same_term` (`:329`) compares sorts and constants by level handle, so the supplied tree is the generated one. The typed entry installs the generated rows | `LevelsIn` of the installed rows, in the first case from the check, in the other two from the generated package, whose levels are the block's and the eliminator's (a lemma about `GenerateViewsT` and `RestoreViewsT`, on the theory side) |

`blockLayoutPos_hosts` carries the first clause to a host: it is a strictly positive lookup in `rows₀`, and the `DExpr` operations commute with the renaming.

## 3. Well-formedness

### 3.1 The proof

`block_wf` is the signed plan with its conclusion re-cut. The chain, with the lemma each step is and where its Lean stands on the trunk:

| Step | Lemmas | Lean today |
|---|---|---|
| Move `FamAxBridge` | `famIndTerm`, `famAuxTerm`, `FamMap`, `famTargetPrimary`/`Extended`, `famAxTarget_to_noRec`, `auxParams_here_var` | move `L/Check/FamAxBridge.lean` (3,294 lines, *measured*) into `SessionTheory` unchanged, with `Layered` importing it from there (imports only `Metalean.Checker.Value.NoRecSound` and `PartialHead`, *read* `:1-2`; brings `NoRecSound` into the new route's imports, so the §0.4 reachability report covers `NoRecSound`) |
| Worlds | `axEnv`, `axEnv_envWF`, `axEnvAux_get_base`, `axEnvAux_get_fam` (IT 2) | `T/Inductive/FamAx.lean:78-124` (*read* as declarations) |
| One metatheorem | `axInst_sound` and its commutation lemmas (IT 3), transcribed from `famAxTarget_to_noRec` | after moving `FamAxBridge.lean` into `SessionTheory`; no `axInst_sound` on the trunk (*measured* by grep over `T/`) |
| Four instances | congruence of axiom types, collapse into the predecessor, stage transport, restoration (IT 3) | as above |
| Readings descend | R1, R2 (IT 4) | to write |
| Collapse of a constructor context | C1, C2, C3 and the per-index judgments (IT 5) | to write; `PiApps.teleFin` in `L/Check/RigidTele.lean` (876 lines) |
| The block | `blockOf`; `primTerm`, `famIndTerm_eq_primTerm` (IT 7.1) | to write |
| `InductiveBlockWF` except auxiliary constructors | the table of IT 7.2; `RecAllowed` | to write |
| Auxiliary constructors | S1, S2, S3, `toPos`, the three fields of `AuxCtorWF` (IT 7.3) | to write |
| Submitted correspondence | the field exchange X and the clauses of IT 8 | statements in `T/Block.lean:176` (`SubmittedIndCorresp`) |
| Generated correspondence | G1 to G5 (IT 9) | `publicRule_iota_sound_primary`, `_aux` in `L/Check/InductiveBridge.lean` (9,472 lines) |
| Stage metatheory | slots, L0 to L8 (IT 10) | on the trunk: `T/Inductive/Slots*.lean`, `Coherence.lean`, `Stage*.lean` (about 4,400 lines in 11 files, *measured*); theorems `slots_back` (`SlotsBack.lean:389`), `inductiveWF_here` (`:604`) |
| The new rows denote | IT 11, items 0 to 6, and P1 | `blockOf_rowsDenote` in `Model/Inductive/Corresp.lean` |

For a safe block, `blockPred` in `Model/Inductive/BlockPred.lean` uses `canonBlockEv` to choose the evidence for the extension. The proof `block_wf` in `Model/Inductive/Corresp.lean` establishes well-formedness of the extended environment. The proof `blockOf_rowsDenote` gives `RowsDenote` for the predecessor’s rows followed by the block’s rows in that same environment.

### 3.2 What changes against the signed plan

1. **Readings are of trees, not of cells.** `Reads` replaces `ExprDenotes` under the views. The lemmas whose only job was to move a reading between arenas are not needed: the session theory's T4 (cells only grow) and `exprDenotes_rawTerm_eq` in S1 of IT 7.3. `reads_map` (a reading maps along an environment prefix) stays. Uniqueness of readings up to conversion (`exprDenotes_unique_defeq_gen`) and its stage form L8 stay as they are; they are statements about `ExprDenotes` and are restated for `Reads` with the same proof.
2. **The conclusion is `RowsDenote`, not the arm of a cut.** The catalogue equation, the ledger and the coupling at the new cut (T13, T14, T10 of IT 11) become the clauses of `block_wf` over `Roles.snocInd`: `Roles.snocInd_extends` is T13 (a), (b); `RowsDenote.axioms` lifts via `Reads.map` along `.step .refl` (since `.inductive` adds no `.const .axiom` head, T14); `ReservedRows.quot` and `quotMk` lift immediately because `ReservedOK` prevents any block row from taking `` `Quot `` or `` `Quot.mk ``; and the remaining clauses of `RowsDenote` at `P.rows ++ rs` are T10 items 1 to 6, with item 0 and item 3 true by construction of `Roles.snocInd`. In addition, because 1a §4 generalizes `reserved.eq` to `canonicalEq` (`Model/Pred.lean:315-317`, covering any block satisfying `HasCanonicalEqAt`, under any name, for import-root quotient copies), `block_wf` establishes `canonicalEq` whenever both rows lie in `rs` by unique reading of the two projection-free canonical types (the same argument as IT 11 item 5 for `Eq`, which does not depend on the block's name), while both mixed cases are impossible: `rEq ∈ P.rows, rRefl ∈ rs` is ruled out because the old former's `RowReadsT` (`Model/Pred.lean:149-151`) binds every constructor name to a coordinate so `P.denotes.dom` places it in `P.rows`, contradicting `BlockFresh`; `rEq ∈ rs, rRefl ∈ P.rows` is ruled out because `BlockLayoutPos` places the constructor row named `rRefl.name` in `rs`, contradicting `Nodup` of `(P.rows ++ rs).map (·.name)`.
3. **One statement in place of two.** The signed plan proves the arm for both values of `fullInd`. `block_wf` is the full form; the positional form's rule clause is a conjunct of it (IT, "Scope").
4. **Certified readings.** The [certified step in IT 11](inductive-theory.md#11-the-successor-world) describes how to carry projection certificates between selected cuts. The stateful proof uses `BlockCheckEv` at each host. For a safe block with fresh names this gives the layout and `BlockEv` for the same block syntax. The function `extendBlock` in `Model/Inductive.lean` uses `block_supported` to supply model support for the extension.
5. **The predecessor is any denoting host `P`.** The signed plan's evidence is "for every coupled `W₀`". Here `Checks` asks for `BlockCheckEv P (b.rename ν) (rs.map (·.rename ν))` at every `P : Pred` hosting the cone under `ν` (`blockLayoutPos_hosts`), and `extendBlock` instantiates at `P` with `BlockFresh` and `ReservedOK` from `hrows`. The proof uses `P` only through `EnvWF`, `RowsDenote` at the rows the block mentions, and the container rows' field exchanges; this is the same use.

### 3.3 Universe coverage, checked clause by clause

| Clause of `InductiveBlockWF` | Depends on the level being positive? |
|---|---|
| `params`, `indices` | no: `TeleWF` with the trivial level predicate |
| `CtorWF` (ordinary fields, recursive fields, target indices) | no: `FieldWF` has no level bound |
| `AuxSortWF.relevance`: `I.level ≤ imax I.level L` for the container's level `L` at the entry's universes | no: from `L = I.level` it is `l ≤ imax l l`, true at every valuation (IT 7.2) |
| `AuxSortWF.params`, `AuxCtorWF` | no: family-only typing and conversion |
| `RecAllowed` (large elimination) | uses the level, and is proved by cases on it (IT 7.2): a block with more than one expanded member eliminates into every sort only when `1 ≤ level`; the one-constructor case gives level zero or index-determined fields |

So a nested block in `Prop` or at `Sort u` is covered by `block_wf` with no extra hypothesis.

## 4. Support for a flat block

`reg = []`, so `ι.nnested = 0` and the goal is `I.SetSmall E₀` (`M/SetSemantics/Environment/Inductive/Constructor.lean:60-64`; *read*): `LevelOK` of every ordinary field's level, and `SetRegular` of every recursive field. `I.LevelOK l` is `imax l I.level ≤ I.level` (`M/Syntax/Inductive/Basic.lean:451-452`; *read*).

**F1 (`levelOK_of_bound`).** If `level = 0 ∨ u ≤ level` then `imax u level ≤ level`. *Proof.* Levels are compared at every valuation `ν`. If `level` is zero the left side is `imax u 0 = 0`. Otherwise `u ≤ level` and `imax u level ≤ max u level ≤ level` at `ν`. The disjunction is the kernel's test as the evidence records it (IT 6.4), read at each valuation: its first branch is `level` identically zero. ∎

**F2 (`levelOK_of_pi`).** If `(Δ).pi B` has sort `u` in a well-formed environment, `B` has sort `level` and `LevelOK u`, then every entry of `Δ` has a sort `v` with `LevelOK v`. *Proof.* By uniqueness of sorts (`M/Metatheory/Unique.lean`) `u = imax v₁ (imax v₂ (… level))`. At a valuation where `level` is zero, `imax vᵢ level = 0`. Where it is positive, every `imax` in `u` is a `max`, so `vᵢ ≤ u`, and `LevelOK u` gives `u ≤ level`. ∎

**F3 (`setSmall_of_ev`).** *Proof.* The first conjunct is F1 at each ordinary field, whose level in `blockOf` is `u f` (IT 7.1). For a recursive field `g`:
- `TeleWF E₀ I.LevelOK Γ (Δ g)°`: the telescope is typed in the predecessor by the second consequence of IT 5.2, and its levels are `LevelOK` by F2 applied in the expanded world to the exit conversion `Φ g ≡ (Δ g).pi (F (t g) P (κ g))` at `.sort (u g)`, with F1 for `u g`; C2 of IT 5.2 carries each entry's sort to the predecessor unchanged.
- `idx₀ i := (κ g i)°`. The equation `fd.indices i = (idx₀ i).map (.step .refl)` is the definition of `blockOf` (IT 7.1).
- `I.IdxWF E₀ (Γ ++ tele) …  idx₀`: each `(κ g i)°` is typed at its entry of the target's index telescope in the predecessor, again the second consequence of IT 5.2. ∎

That the binder domains are typed in the predecessor is strict positivity: the walk refuses a family occurrence in a domain (IT 5.2), and the collapse removes the families from what remains.

## 5. Support for a nested block

The goal is `(blockOf P b syn bev).NestedSupported₀ P.E` (`M/Typing/NestedSupported.lean:1070`). The plan for it is the nine files under [stateful-layer-m1c/](stateful-layer-m1c/), one per proof. Each gives its definitions and statements as Lean text and its proofs by the lemmas they use. This section says which file proves which field, and what the files change outside nested support.

### 5.1 The fields and where they are proved

`NestedSupported₀` has the fields `ordSmall`, `recSmall`, `recIdxNoHere`, `primAuxParamsUniform` and `graph`; `graph` gives a table of states `S`, a certificate `NestedStateValid₀` for each (whose constructors are `NestedCtorValid`), and, when the block's level can be zero, a `NestedZeroGraph`. The labels N1 to N8 are the ones sections 0 and 1 use.

| Label | Field | File | Main statements |
|---|---|---|---|
| N1 | `ordSmall`, `recSmall`, `recIdxNoHere` | [primary-states.md](stateful-layer-m1c/primary-states.md) | `nested_ordSmall`, `nested_recSmall`, `nested_recIdxNoHere` |
| N2 | `primAuxParamsUniform` | [metalean-uniform.md](stateful-layer-m1c/metalean-uniform.md) | `prim_aux_params_uniformOccs`, `uniformOccs_primMap_selfUniformNoRec`, `blockOf_primAuxParamsUniform` |
| N3 | the table `S`, `auxIdx`, `haux`, and `NestedStateValid₀` apart from its constructors | [primary-states.md](stateful-layer-m1c/primary-states.md) | `nestedStates`, `nestedStates_paramsTyping`, `nestedStates_levelRel`, `nestedStates_levelOk`, `nestedStates_haux`, `nestedStateValid₀` |
| N4 | `NestedCtorValid`: `isChild`, `ordNonChild`, `ordChild`, `targetNoHere` | [ctor-valid.md](stateful-layer-m1c/ctor-valid.md) §§1–2 | `wr`, `auxIsChild`, `defAuxOrdCtx_to_ctorOrdCtx`, `aux_ord_spec_setup`, `pi_tele_levels_noRec`, `aux_ordChild_teleSmall`, `aux_ordNonChild`, `aux_ordChild`, `aux_targetNoHere` |
| N5 | `NestedCtorValid`: `recTargetIdx`, `recTargetMatch`, `recTeleNoHere`, `recIdxNoHere` | [ctor-valid.md](stateful-layer-m1c/ctor-valid.md) §§3–4 | `wrRec`, `SpecOrigin`, `specOrigin_init`, `auxRecTargetKeyMatch`, `aux_recField_valid`, `auxRecTargetIdx`, `auxRecTargetMatch`, `nestedCtorValid`, `cert_child_exit`, `cert_rec_exit`, `cert_rec_key_sibling`, `cert_rec_key_aux_spec` |
| N5′ | a recursive exit's target is mentioned in the field | [zero-graph.md](stateful-layer-m1c/zero-graph.md) §2 | `exit_mentions_priv` |
| N6 | `NestedZeroGraph`: `idxTyping`, `ihChild` | [zero-graph.md](stateful-layer-m1c/zero-graph.md) §6 | `zero_idxTyping`, `zero_ihChild` |
| N7a | `NestedZeroGraph.rank`, every container ordinary | [zero-graph.md](stateful-layer-m1c/zero-graph.md) §§3–4 | `sibEntry`, `groupRank`, `no_child_in_group`, `zero_rank_ordinary` |
| N7b | `NestedZeroGraph.rank`, some container nested | [zero-graph.md](stateful-layer-m1c/zero-graph.md) §5 | `FamilyMap`, `familyMap_of_layout`, `famAux_state`, `cert_rec_key_aux`, `backed_of_matched`, `recBacked_of_matched`, `zero_rank_nested` |
| N8 | the zero check's template is the run that installed the container | [provenance.md](stateful-layer-m1c/provenance.md), [zero-graph.md](stateful-layer-m1c/zero-graph.md) §5 | `Installed`, `Pred.Provenance`, D1 to D5; `familyMap_of_layout` |
| | assembly | [zero-graph.md](stateful-layer-m1c/zero-graph.md) §7 | `zero_capable_iff`, `block_zeroGraph`, `block_nestedSupported₀`, `block_supported` |

Three files hold what N4 and N5 stand on:

- [exposure.md](stateful-layer-m1c/exposure.md): head exposure without the level slack of `ExposeStepT` (`ExposeStepCanon`), its soundness on readings, the world `defAuxEnv` in which each private family is a transparent definition of its container application, and the specialization of a container's opened constructor to an entry (`specOpen`).
- [partial-replacement.md](stateful-layer-m1c/partial-replacement.md): the relation `PartialRepl` between a specialized container field and the entry's field, in which some container applications are replaced by private families; its closure under the walk's steps in both directions, and its reading lemma.
- [provenance.md](stateful-layer-m1c/provenance.md): every inductive head of a predicate other than the seed is the `blockOf` of a recorded accepted step, with that step's layout and rows; the facts about an installed container that N4, N5, N7b and N8 use are its lemmas D1 to D5.

The route of N4 in one paragraph. `NestedCtorValid` is stated in the positional ordinary prefix of the container's constructor, and the evidence of the block types the entry's fields in the written prefix, so the conversions are rebuilt in the ordinary prefix: the container's own walk on its public constructor field (from provenance) is specialized to the entry, the specialized field and the entry's written field are related by `PartialRepl`, the two walks are run in step, and the entry's terms are read in `defAuxEnv` over the ordinary prefix, where the private families unfold. `defAux_to_noRec` then carries the result to the judgments `NestedCtorValid` asks for.

The route of N5's key in one paragraph. The zero graph compares targets as registry entries, and two entries whose keys agree only up to level evaluation are different entries, so the key of a native recursive field's target is needed literally. The readings above compare levels by evaluation and cannot give it. `SpecOrigin` relates the container's expanded field to the entry's specialized field so that a member of the container's block and a private family of the container, the two heads a key is read from, correspond literally; it is kept by every step of the walk, and its two head inversions give the key.

### 5.2 What the files change outside nested support

*In `Metalean`.*
- `primAuxParamsUniform` asks `Expr.SelfUniformNoRec` in place of the syntactic `Expr.SelfUniform`: the closure of `SelfUniform` under family-only conversion and the term constructors, with a rule for a projection out of a predecessor structure ([metalean-uniform.md](stateful-layer-m1c/metalean-uniform.md)). The syntactic predicate fails for every `blockOf` with a parameter, because `primMap` writes a primary family as a λ-term. The one consumer, `midAtoms_auxParams_eq`, is re-proved from `midAtoms_denote_eq_of_selfUniformNoRec`.
- The zero graph does not ask the table of states to be injective, and its rank is stated per group ([metalean-rank.md](stateful-layer-m1c/metalean-rank.md)): `NestedCtorValid.recTarget` becomes the data `recTargetIdx` with `recTargetMatch`; `NestedOrdEdgeBacked` and `NestedRecEdgeBacked` take the family map; `NestedZeroGraph.injective` is deleted; `rank` is `∃ famIdx rank hstate, … ∧ ∀ k₀, NestedRankAt S hvalid famIdx rank hstate k₀`. The theory supplies one state per registry entry, `S a := NestedState.ofAux I a`, with `auxIdx := id`.

*In the interface of section 1.* `GroupPartition` gains the fields `occ`, `whole` and `complete`, and `ZeroCheckNestedOK` gains a clause that pins each group's template to the container's rows ([layout.md](stateful-layer-m1c/layout.md)). `Term.UniformOccs` asks, at a literal, that no name its expansion reads is a primary of the block ([layout.md](stateful-layer-m1c/layout.md) §3). All are clauses of `BlockLayoutPos`, so milestone 3 proves them of the kernel's run and `blockLayoutPos_hosts` carries them; the file says what the kernel code does for each. None changes what the kernel accepts.

*In the model's soundness proof.* `Pred.Provenance` is a property beside `Pred`, established at the seed and kept by every step ([provenance.md](stateful-layer-m1c/provenance.md): `provenance_seed`, `provenance_ext`, `provenance_block`). `block_supported` takes it as a hypothesis, so `extendBlock` and `Model.extendPred` take it as an argument, `extendPred_provenance` returns it for the extended predicate, and the fold behind `sound_of_inv` carries it with the predicate. `Sound`, `K_sound`, `Checks` and `Inv` are unchanged. A later milestone that folds `extendPred` from the seed (milestone 5's `trace_sim_core` and `realizes_step`, milestone 6's `dag_trace_sim`) carries it the same way. The fold supplies the provenance argument internally.

*Nothing else.* The files add no hypothesis to `kernel_sound`, no clause to `BlockEv`, and no kernel check.

## 6. Size

Lines of Lean per part. "Planned" is the estimate made before the part was written; "Written" is *measured* on `origin/model-m1c` at `d219be0e14` (`theory/Model/Inductive/`, 51,914 lines in 20 files, no `sorry`). The basis column says what the estimate rested on, because that decided how good it was.

| Part | Planned | Written | Basis of the estimate |
|---|---|---|---|
| `axInst_sound`, its commutation lemmas and four instances | 2,500–4,000 | 2,136 (`AxInst`) | an existing proof: `famAxTarget_to_noRec` and its commutation lemmas, about 1,900 lines of `FamAxBridge.lean` |
| Collapse, the block, `InductiveBlockWF`, S1 to S3 | 1,500–3,000 | 12,221 (`Collapse` 1,685, `Block` 982, `BlockWF` 1,285, `ReadsTheory` 2,975 [S1/R2/C3], `StageMaps` 1,237 [S2/S3/aux idx], `ReplaceTheory` 4,057 [queue/S2/S3]) | an existing proof of a weaker statement (`inductiveBlockWF_of_famAx`, ~450 lines), plus statements only for S1–S3 on `OpenTerm`/`Reads` |
| The interface of section 1 as definitions | not counted | 2,106 (`Syntax` 646, `Layout` 473, `Generate` 373, `Evidence` 614) | none |
| Submitted and generated correspondences on `Reads` (IT 8, 9) | 1,500–3,000 | 26,371 (`FieldExchange` 2,232, `PrimaryExchange` 4,032, `RecSpec` 2,700, `RecRows` 3,286, `RecGen` 6,991, `RecBuild` 4,493, `RecPrefix` 2,637), with `RecFinal` (final assembly of recursor rows) still to write | statements only |
| Support, flat | 150–300 | 243 (`FlatSupport`) | section 4, a short direct proof |
| Rows denote, P1, `block_wf`, `blockLayoutPos_hosts` | 500–1,000 | 8,837 (`PropProjNew`, proving P1 `blockOf_propProj_here`, `WrittenCtorTeleT`, `SupportConvT`); former/ctor `RowReadsT`, `block_wf`, `blockLayoutPos_hosts` and `Step.lean` wiring still to write | IT 11; statements only for P1 over `OpenTerm`/`Reads` |
| Support, nested (section 5, all nine files, with the two `Metalean` changes) | 9,600–23,600 (first reviewer); 6,000–10,400 (second reviewer) | none | exact statements in the files. The two ranges are each reviewer's own and are not reconciled. First reviewer's basis: the lower end takes the existing S1, S2 and collapse lemmas to apply in the ordinary prefix as they stand; the upper end applies the overrun measured below to the parts with no neighbouring proof (`PartialRepl` and its reading lemma, the zero graph's rank), and counts `SpecOrigin` at 400–1,000 by the shape of `PartialRepl`'s closure lemmas. Second reviewer's basis: per-file component count grounded in `AxInst`/`FlatSupport`/`ReplaceTheory` (M-A/N2 500–900, M-B 250–450, provenance + layout 350–650, primary states 350–650, exposure + `defAuxEnv` + `specOpen` 1,000–1,700, `PartialRepl` 800–1,400, `ctor-valid` N4/N5 + `SpecOrigin` 1,550–2,750, zero graph + assembly 1,200–1,900) |
| `Metalean` `NestedCtorValid`/`StateEqNoRec` relaxation | 1,000–2,000 | done on `origin/kernel-metatheory` and `origin/model-m1c` (`1b172c6abb`, `ba76bc9a31`: +2,179 / −5,084 across 7 files under `kernel/verification/metalean/`, net −2,905) | the edit list of §0.4 against existing proofs |

What the written parts show: estimates that rested on an existing proof or concrete edit list came out on target (`AxInst` 0.5–0.9×, `FlatSupport` 0.8–1.6×, `Metalean` §0.4 ~1.1× insertions); parts that had to build `OpenTerm`/`DExpr`/`Reads`/substitution algebra from statements only came out at 4–8× (Collapse..BlockWF/S1–S3) to 9–18× (IT 8–9 and P1). The planned total of 9,200 to 18,100 lines was therefore not an estimate of the whole. A part is ready to be proved when the plan gives it as an existing proof to transcribe or as exact Lean statements with every hypothesis checked against the interface it consumes; a size is then given with its basis, and two reviewers need not agree on it.
