# A set model for nested inductive blocks

## Goals

Interpret the recursor of each auxiliary view on every inhabitant of its **installed public type**. For supported positive nested positional blocks, declaration checking supplies a calculus certificate, and the certificate extends a set model of the genuine predecessor. In the resulting environment a closed proof of `∀ P : Prop, P` would denote a member of the empty set. This discharges the set-model part of discipline 7 of the kernel contract for this fragment.

## Sketch

Fix a ground level instance and a reachable outer parameter tuple. A candidate table X contains only primary keys and values. To interpret an earlier container at X, apply its already installed family to the denotations of its specialized parameters.

To prove monotonicity, decode a member of that public fibre as its actual constructor pack. Move its fields to the larger candidate by induction on the rank of the pack, then apply the same constructor at the same result key. A small W-type bounds the possible bodies across all primary keys. Knaster–Tarski gives a bounded fixed point of the primary operator.

Assemble these tables across parameter tuples. Locality identifies the global and fixed-tuple interpretations where a primary recursive field targets a public auxiliary. Decode either a primary or an auxiliary major, apply its minor, and make each IH call at the rank of the selected applied field.

This gives recursor typing for both propositional and data motives and both typed ι equations. The argument requires positive primary level at every valuation and positive level for earlier states with a constructor. It uses the fixed-point equation and public decoding; it needs no induction on stages of the least fixed point (`NI`, `NM`).

## Builds on

Lean proof references are relative to `kernel/verification/metalean/Metalean/`. NI abbreviates `SetSemantics/Consistency/NestedInductive.lean`, NM abbreviates `SetSemantics/Consistency/NestedModel.lean`, and NS abbreviates `Checker/Value/NestedSound.lean`.

Family-only typing, public views and IH slots are specified in `lab/ideas/kernel-soundness/nested-inductive-metatheory.md`. The source-to-positional obligations are in `lab/ideas/kernel-soundness/inductive-admission.md` and `lab/ideas/kernel-soundness/kernel-end-statement-leap.md` §1.4.

The source audit below refers to `kernel/src/` and stock Lean `v4.36.0-rc2`. The set metatheory uses `propext`, `Classical.choice`, `Quot.sound` and `Cardinal.exists_inaccessibles`. The last supplies the universe hierarchy (`SetTheory/Cardinal/Inaccessible.lean`).

## Open questions

- **Open — zero valuation.** Construct a public presentation with induction evidence for erased majors, validate all advertised IHs, and connect it to a checker. A nested block at `Sort u` must handle u = 0 even when every use of interest is at a positive instance.
- **Open — source correspondence.** Prove that specialization, field exchange and restoration connect the submitted public types and generated rules to the same supported positional block. The positional graph starts from installed earlier declarations.
- **Open — real classical bases.** Realise a dependency-closed sub-history of the library that omits unmodelled axioms, and model its exact seed and each retained axiom in predecessor order. The full stock prefix containing `sorryAx` and `Bool.false` is inconsistent.
- **Open — Rust executions.** Exhibit those positional formation and support witnesses for the declaration actually settled at the selected Rust cut, including imports under their stated premises. Agreement on examples does not supply the refinement.
- **Open — verifier interface.** The model uses the subset of the certificate below. Align the record, checker and bridge with it and prove the weakened theorem; all references to executable acceptance at the pin concern its full checked record.

## Admission conditions

Let E₀ be the modeled declaring predecessor, I the positional block and E′ its actual extension. A state identifies an earlier head and sort, its level instantiation and its parameter expressions over the outer parameters of I. An advertised view names such a state as a recursor target.

Other states can be needed to analyze its fields. At positive primary level L = n+1, a primary fibre must be an element of Uₙ; its indices can live higher. All level inequalities below hold at every valuation (`NI`).

### 1. Prefix and ordinary heads

Carry well-formedness and the actual interpretation at each earlier head through genuine prefix extension. Keep the native `SetSmall` witness on an ordinary block, including predecessor typing for its recursive keys. Both ordinary and nested heads expose typed rules, constructor introduction, the actual tagged pack and decoding at positive carrier levels, and empty fibres for constructor-free sorts.

Keep the native Eq interpretation at its own head for quotient extension (`SetSemantics/Environment/Inductive/Constructor.lean`, `SetSemantics/Consistency/Environment.lean`, `NI`).

### 2. Parameters, domains and keys

Type each state's parameter expressions sequentially in the family-only judgment at the outer parameters. A primary reference in a classified positive field has the formal levels and outer parameters. Where a primary recursive field uses an advertised auxiliary target, its interpretation at reachable p must agree between the global assignment and the candidate fixed at p.

Checking `SelfUniform` on those parameter expressions suffices. The global auxiliary recursor can itself use parameter typing at its actual arguments. Internal state validity requires typing throughout the graph.

Each index of a primary recursive field must be the weakening of a predecessor expression over the outer parameters, ordinary fields and recursive binders (`recIdxNoHere`), so its key agrees both between candidates in the monotonicity proof and between the global and fixed-tuple assignments (`NI`, `NM`).

### 3. Positive public fields

Close a finite graph under every advertised view and every actual child target, including a native edge to a sibling or an instantiated auxiliary of an earlier nested block. Mark each specialized ordinary position as nonchild or child. In the actual prefix, a nonchild domain converts in the family-only judgment to a predecessor expression avoiding earlier child variables.

A child converts there to a dependent product over predecessor binder domains ending at the selected head and actual indices. Its binder domains avoid earlier child variables, with the mask lifted at each binder. Native recursive binder domains likewise have avoiding predecessor representatives.

The keys of newly positive fields and native recursive and result keys have predecessor representatives at the full field and binder arity; the same retained field values may occur in those keys. These are conditions on public formation, independent of the number of IHs assigned to that constructor (`NI`).

### 4. Body bound

Require 1 ≤ L. For each earlier state whose sort has a constructor require 1 ≤ L_st ≤ L. Bound the levels of primary ordinary fields and primary recursive binder domains, and of binder domains of newly positive fields with live targets, by the owner's `LevelOK`. Here every primary target is live for that test; an earlier target is live when its sort has a constructor.

Earlier native field bounds come from its installed public witness. Constructor-free earlier sorts are empty at every key, even at arbitrary parameters, and need neither of the two state level inequalities. Source admission §8 also requires equality of restored view levels with L (`NI`, `SetSemantics/Consistency/Environment.lean`).

### 5. IHs, elimination and structures

The block is calculus-well-formed. For each advertised IH, M8 types its binder telescope and indices and equates the selected **whole** installed field to its product in the actual public context. Different slots may select the same field, and some fields may have no slot.

M6 and the use-time `RecAllowed` remain calculus conditions. The positive fold can type the result at either motive level from the typed minors and the positive-major hypothesis; it uses no extra motive restriction. A genuinely nested owner cannot qualify for structure η. Earlier eligible structures keep their own rules (`Typing/Defs.lean`, `NM`).

## The least family and its universe

**Family-only staging and the fixed outer tuple (mechanised).** The family-only semantic theorem takes any assignment agreeing on predecessor atoms and correctly sorting the new families, and any substitution satisfying its actual local context. Previous head rules remain available. Instantiate it at `candAtoms X`: at the chosen level vector and parameter tuple it reads a primary fibre from X if that fibre is small, and otherwise returns ∅; other tuples receive ∅.

Thus even evaluating an earlier parameter under a candidate uses a sorted assignment. At state k and index i, `stateFibre k X i` applies the earlier installed atom at its actual earlier level vector, specialized parameters and i. No new auxiliary carrier is allocated (`SetSemantics/Soundness/NoRec.lean`, `NI`).

**Monotonicity at public keys (mechanised).** Let X ⊆ Y have small primary fibres. From membership of v in an earlier fibre at X, induct on rank(v), generalizing state and key. A constructor-free sort has no such member. Otherwise its positive level permits decoding v into a constructor and ordered tuple.

Transfer that tuple field by field. A nonchild has the same domain via its predecessor representative. At each applied positive field use X ⊆ Y for a primary child or the induction hypothesis for an earlier state. Native recursive functions transfer pointwise at equal binder domains and keys.

Applying a field cannot increase its rank, and the field is strictly below its pack. The result key agrees because its expression is predecessor-scoped and its local values are identical. Earlier constructor introduction and the pack equation reconstruct v at Y. This compares arbitrary set tuples of the right arity; it needs no fixed independent index telescope for the earlier state (`NI`, `SetSemantics/Inductive/Nested.lean`).

**The primary operator (mechanised).** Form the union over primary constructors of pairs consisting of their output key and their actual tagged packed arguments, with fields legal at X. Monotonicity follows by the primary field equations and the preceding result on earlier public fibres.

For `Tree | node : List Tree → Tree`, the input to node is an inhabitant of installed List at X. Its nil and cons cases are those of that List; X ranges only over trees. Nesting through an earlier Rose with a List field requires another state in the verification graph, while the table still has only primary keys (`NI`, `Checker/Value/Test.lean`).

**A uniform bound (mechanised).** A W-tree shape records the primary or earlier state, constructor and a tuple of ordinary labels with child slots replaced by placeholders. Positions record the native recursive fields and the live, newly classified child fields, with their binder arguments.

Guard domains so they are small everywhere; prove the guards agree at reachable arguments. Replacing child slots changes locals, so ordinary and binder domains need the avoidance witnesses of condition 3. Forget keys in these shapes. Decoding a real value and reabstracting each field from its pointwise children puts its **actual public pack** in the image of tree evaluation.

For a newly positive field ending in a constructor-free earlier sort, a legal function into empty fibres has empty trace. The bound does not delete that field's formation requirement. The W-type cardinal bound and universe closure place its whole image `closedSet` in Uₙ, uniformly across keys (`NI`).

**Fixed point (mechanised).** Bound the primary keys separately in an ambient universe using their genuine index telescope. Show `primaryStep` maps every subset of the key/body product back into it. On that interval all primary fibres are small and the monotonicity lemma applies.

The library bounded least fixed point therefore satisfies Φ(X*) = X* and is contained in the bound. The two inclusions of this equation give introduction and decoding at a reachable parameter tuple. The W-tree image is a size bound; the fixed point contains legal key/pack pairs. No later fold or equation invokes leastness against arbitrary pre-fixed families (`NI`, `SetTheory/ZFC/FixedPoint.lean`).

## Interpreting the rules

**Global carriers (mechanised).** At each typed outer tuple use that tuple's fixed table; use ∅ at ill-typed parameter tuples. New constructors return the public tag and ordered pack. At the chosen reachable p the resulting global and fixed-tuple assignments agree on all primary indices.

Family-only locality transports the parameters of the earlier auxiliary targeted by a primary recursive field, giving equal interpretations of that field across the two assignments. This is the transfer needed for global primary introduction and decoding. Auxiliary decoding takes its major from the installed earlier head at its *global* actual parameters (`NM`).

**One fold at both motive levels (mechanised).** Fix actual parameters, motives and minors. Choose the constructor and fields of the decoded pack; injectivity makes the choice unique at a given view. Call its minor on the public fields, followed by IHs in slot order. Each IH abstracts the declared binder telescope and recursively evaluates the selected applied field at its declared child view and key.

Its rank is strictly below the major independently of the view label and key. Induct on this rank to obtain membership in the motive at the actual key and major. For a propositional motive that member equals ∅, although its computation is the same minor application. Duplicate view labels may use different minors (`SetSemantics/Inductive/Nested.lean`, `NM`).

**Primary and auxiliary ι (mechanised).** Install the folds as the new recursor atoms. Transfer the carrier and field expressions from the intermediate assignment using the evidence that they do not use those new recursors. For primary ι apply the fold equation to the actual new constructor pack.

For auxiliary ι obtain the pack equation of the actual earlier constructor and apply the auxiliary fold equation. Interpreting the stated RHS uses the same dependent substitutions, selected fields and binder lifts; both equations include membership at the instantiated motive. `PublicSound` supplies these rules and actual public decoding under genuine prefix extension (`NM`).

## How to certify the presentation

**What a positional check must derive.** Fix `EnvWF E₀`, the denoting runtime array and the installed I with its general calculus certificate. Form ΓP from the real outer parameter telescope in E′. M1–M5 type the primary parameter, index, ordinary and binder telescopes and primary result and recursive indices at their dependent prefixes.

Require predecessor-scoped primary recursive indices as well as the bounded recursive binder formation used by the set model. For every state type its specialized parameter tuple sequentially by `DefeqNoRec E₀ I ΓP`; for each specialized constructor use the actual ordinary prefix, child-typed locals included.

Classify every field using the family-only whole-domain `TypeEqNoRec`, avoiding representatives and bounded live telescopes of conditions 2–4. Retain the native predecessor equations at full local arity. M8 separately gives `TeleWFNoRec`, sequential `DefeqNoRec` for its indices, and `TypeEqNoRec` on the selected field in ΓP extended by the complete public field telescope.

No second certificate for every formation key at a thinned local context is needed by this model (`NI`, `Typing/Defs.lean`, `Checker/Value/CheckSound.lean`).

**Verifier at the implementation pin (mechanised).** Discovery proposes a finite graph; verification checks every advertised seed, every listed state and every edge. It checks state scope, level and argument arity before indexing the predecessor.

An independent specialized ordinary domain can use the earlier constructor's formation by typed substitution, avoiding a fresh reduction. Otherwise the family-only check runs in the real dependent prefix; after choosing a Π-binder representative it checks the rest in that extended context.

Native target composition instantiates both earlier levels and terms. The bridge obtains no-projection evidence and denotation for the actual state parameters from sequential typing and matches states to the installed I. Failure of a search proves no impossibility; at the pin the Boolean graph path can return a definite rejection on fuel exhaustion (`Checker/Value/Check.lean`, `NS`).

**Checks to remove from positive support.** The pinned record additionally requires independent earlier index domains, absence of earlier child variables from native result keys, native recursive keys and newly positive keys, and `SelfUniform` on every state parameter. Remove those index-domain and key-mask tests, retaining the predecessor representatives and the ordinary/binder masks used by the size proof.

Check locality where a primary recursive field targets an advertised view. Maintain sequential parameter typing and graph closure for all states. The auxiliary key may contain a previous child local because both candidate interpretations compare exactly that same value. Removing the extra interface does not remove the dependent argument checks inside the restricted inference that establishes whole-field conversion (`Checker/Value/NoRec.lean`).

For example, a constructor-free `EmptyIx (A : Type) : A → Type` at T legitimately has a moving index domain and empty fibres at every key. These changes specify a weaker verifier; acceptance by it is not the compiled theorem at the pin (`NI`, `NM`, `NS`).

**Independence up to conversion.** At specialization A = T, `(fun _ : A => Nat) x` as an entire field exposes Nat by head β. As the *domain* of `(z : (fun _ : A => Nat) x) → A` it is inspected under the exposed Π by source admission §5, which requires the domain as written to be clean.

The positional proof can instead use Nat as a family-only convertible binder representative. Native recursive binder and key witnesses at the pin use literal equality to a mapped predecessor expression (`lab/ideas/kernel-soundness/inductive-admission.md` §5, `Checker/Value/Check.lean`).

## Boundaries and counterexamples

The following are calculus examples and paper arguments. They distinguish consistency conditions from restrictions of a particular verifier.

### 1, ordinary witnesses, and 2, fixed recursive keys

`Bad : Prop → Prop` with `base : Bad False` and `flip : Bad (Bad True) → Bad True` meets Result A, whose recursive field indices may mention the current former. With motive `fun p _ => p → False` the base minor is identity. At flip the IH has type `Bad True → False`, so applying it to `flip h` proves the motive at True.

Hence n : ¬Bad True. Propext identifies Bad True with False. Transport base along the inverse equality under Bad to get h : Bad (Bad True), and n (flip h) gives False. An ordinary `InductiveWF` witness rules out this child key. Separately, interpreting arbitrary `Eq`-shaped rule packages without the native equality-separation theorem does not justify `addQuotient`.

### 2, locality and actual keys

A primary field ending in `List (Tree (A × A))` can query a different outer tuple. An earlier index *domain* may move without affecting the positive proof: `EmptyIx T` has empty fibres at every tuple. In `Evil (A : Type) : (A → Prop) → Type` with key `fun _ : A => True`, specialization at T also puts T in an actual key. Removing the earlier index-domain condition still leaves the key condition. High fixed index types are allowed (`Checker/Value/Test.lean`).

### 2–3, typed order and correspondence on whole fields

An equation purporting to project the first of two Boolean fields but returning the second contradicts its claimed public meaning on (true,false), although either term has type Bool. For dependent fields an unproved permutation may also change the type of a later field.

A proposed view containing a junk major outside the generated public constructors fails elimination into the proposition “has formation evidence”. Sharing one unlabelled fold between two copies of List B could force two freely chosen nil minors to agree. These failures concern the implementation or interpretation of the indicated operations.

### 3, positivity at the actual use

With ordinary `Neg A` storing A → False and `B.node : Neg B → B`, use zero auxiliary IHs. The ordinary type Neg is admissible. In the new block pack : (B → False) → B is the composite of mk and node, and unpack : B → B → False returns its field by the paired eliminators. Thus d b := unpack b b gives d (pack d) : False by iota. This block satisfies Result A. See `lab/ideas/kernel-soundness/nested-inductive-metatheory.md` §2.2.

### 3, checking binder domains and output keys

`D (A : Type) | lo | hi | branch : (A → D A) → D A` has no ordinary field in branch. In `B.node : D B → B` the specialized recursive binder domain is B. From the new eliminator get out : B → D B with out(node x) = x. D's own eliminator extracts branch's function (constant lo at either leaf); another distinguishes lo from hi.

Thus encode(p) := node (branch (fun b => if p b then hi else lo)) and evaluation of the extracted function followed by this discriminator give read (encode p) x = p x. Taking p(x) = !(read x x) and x = encode p contradicts Boolean discrimination. Empty auxiliary IHs suffice. Checking only earlier ordinary fields would miss this example. Likewise `Stamp (A : Type) : Type → Type` with `mk : Stamp A A` has fixed index *domain* but its inhabited output key moves with A.

### 4, stored data and branching

`Big (X : Type) : Type 1` with `mk : Type → X → Big X`, and `Small : Type` with **both** `base : Small` and `node : Big Small → Small`, satisfy Result A with a data view. Define code A := node (Big.mk A base). Choose both motive values to be Type and minors returning Unit at base, the auxiliary result at node and A at Big.mk.

The decoder has El(code A) ≡ A. It injects U₀ into a member of U₀, impossible. Without base the everywhere-empty Small is a solution. For branching, a small data type with two distinguishable leaves and `sup : (Type → Small) → Small` would admit projection of the function at sup (a constant function at each leaf), giving an injection of all such functions into Small. Cantor's theorem rules it out. Both size arguments concern the set model.

### 5, erased observation

`PBox (A : Type) : Prop` with `mk : A → PBox A`, and `B : Type` with `leaf : Bool → B` and `node : PBox B → B`, violate (M6). Give mk an IH on its field. With constant Bool motives, return the Boolean at leaf and the IH at mk and node. Iota distinguishes node (mk (leaf true)) and node (mk (leaf false)), while proof irrelevance identifies the two PBox proofs.

This derives False **if** such a recursor is licensed. A data selector from a proof storing Bool has the same problem. This demonstrates danger from unrestricted relaxation of relevance, not necessity of (M6) for a view with separately recoverable contents.

**Covariance does not suffice.** Let `Cont (X : Type) : Type` have one constructor `mk : ((X → Prop) → Prop) → Cont X`, and let `C : Type` have `node : Cont C → C`, with zero auxiliary IHs. This meets Result A and the numerical bounds.

Double precomposition gives the continuation parameter a covariant action. The joint eliminator nevertheless gives an unpacker with unpack (node (mk f)) ≡ f. Set i(P) := node (mk (fun Q => ∀ x, Q x ↔ P x)) for P : C → Prop. If i(P) = i(Q), apply unpack to the equality, evaluate at P, and transport reflexivity to obtain ∀ x, P x ↔ Q x.

Write R c := ∃ P, i(P) = c ∧ ¬P c. A witness for R(i(R)) yields ¬R(i(R)) by the pointwise equivalence. Conversely, ¬R(i(R)) gives a witness by taking P = R. The two implications yield False intuitionistically. The obstruction holds independently of a choice of set encoding for functions.

**Internal consequence of the seeded size example.** Invoking Girard’s inconsistency theorem for the pure type system λ* also turns the Small/Big decoding equation into a syntactic contradiction. Interpret λ* types as elements of Small, its universe as code(Small), and a product at a : Small and b : El(a) → Small as code(Π x : El(a), El(b x)).

Decoding computes these types by iota. Variables, abstraction, application, substitution and β then translate directly. A λ* term of Π X : *, X yields a term of Π x : Small, El(x); instantiate at code(Empty) and eliminate. The set-size contradiction itself needs no paradox theorem.

**Unequal levels.** A constructor-free `VoidP (X : Type) : Prop` may occur as a positional view of `B : Type`; it supplies no major. A nonempty `Token (A : Type 1) : Type | star` inside a primary at `Type 1` satisfies the model's two inequalities while failing source admission's equal-level requirement.

For `PropBox (P : Prop) : Type | mk : P → PropBox P` and `T : Prop | seed | node : PropBox T → T`, the positional test passes `checkGeneralInductive` and fails `checkNestedConsistency`. The primary violates `levelPos` (`NI`) and the nonempty data view exceeds its level (`Checker/Value/Test.lean`).

## From temporary-block checks to public clauses

**Positive positional route (mechanised).** For an accepted positional declaration, the general checker supplies the denoted I, well-formedness, bounded primary recursive telescopes and header denotation. On that very I, the public graph check supplies `NestedSupported`.

A native field whose type becomes a positive child on specialization is checked even if it has no advertised IH. Constructor identity comes from indexing the actual predecessor block at its head and sort. Formation, decoding and auxiliary ι use its installed public operations. This proof starts after positional syntax has been supplied (`NS`, `Checker/Value/CheckSound.lean`, `NM`).

**Open — public generation from submitted syntax.** Relate the submitted block, each copied constructor, its fields in public order, its specialized keys and its chosen IHs to the installed positional package and the generated ι RHS. In particular the variable permutations between source and positional field order must type in both directions and carry the actual keys and applied fields through the binder lifts.

`(true,false)` distinguishes two well-typed selectors returning different fields. Whole-field checking on the installed graph supplies positive model support but does not identify a separate source program's output with those fields.

A phantom source argument may even refer to the new constructor if checked only in the restored public environment, outside M7 (`lab/ideas/kernel-soundness/kernel-end-statement-leap.md` (`toMeta`, `toLean`), `lab/ideas/kernel-soundness/inductive-admission.md` §5, `Typing/Defs.lean`).

**Open — erased majors (paper argument only).** At a valuation with primary level zero every inhabitant of a primary proof fibre denotes ∅. Its rank cannot distinguish a parent from a child. A sufficient alternative is a finite system of positive public formation clauses over fixed typed key spaces, with each constructor's legal field tuples, result key and public output, and a formation premise for every applied child selected by an IH.

Keep premises even when their values erase. A membership tree records a view, a constructor and its legal fields, with a subtree for every admissible argument tuple of each child function. Interpret a legal node by the public pack in data and by ∅ in Prop. Distinct labels for the same carrier retain their own minor and IH choices.

Grafting proves closure using set-indexed choice; peeling proves exhaustion; tree induction gives leastness. Bounding labels and branching in an ambient universe makes the trees a set. If positive stored bodies also occur, bound those bodies separately in their declared universes, forgetting keys and pruning erased branches only for that bound.

For example, a field of type `Nonempty X` stores ∅ when inhabited, yet its formation premise holds at a singleton X and fails at empty X.

At a frozen primary X, identify the least public auxiliary solution with the earlier public instances at their specialized parameters by transporting legal tuples and outputs in both directions; this identification is an extra premise until proved.

For a simultaneous least solution (X*,Y*) of the proposed clauses, the least auxiliary family at fixed X* is contained in Y*. Conversely, that smaller auxiliary family together with X* is pre-fixed by monotonicity, so joint leastness gives the reverse inclusion.

This argument requires an independent fixed-base presentation or justified transports; the positive data proof compares the installed fibres directly. For a propositional motive, apply the minor at each node to the induction hypotheses on the selected subtrees. Membership in its motive then licenses the erased public value ∅. An empty public proof value alone does not exhibit a constructor or any of those premises.

**Ordinary Prop container (paper argument).** At fixed reachable parameters its installed sort is `propSet 0` of a fibre of the raw least block `indSet`. Raw entries with formation trees are closed under its constructor operator by grafting, so leastness gives a tree for every raw member.

Erasing recursive fields pointwise turns that tree into public evidence. Conversely, induction on public formation puts each applied recursive child in its installed public fibre. On the resulting typed field, `recoverRecField_mem` gives a legal raw field and `eraseRecField_recoverRecField` returns precisely the supplied public field.

Native constructor introduction gives a raw parent with the prescribed key and public output. These two inclusions identify the least public family without assuming injectivity of proof erasure (`SetSemantics/Environment/Inductive/Model.lean`, `SetSemantics/Inductive/Recursion.lean`, `SetSemantics/Inductive/Constructor.lean`).

For example `Q (p : Prop) : Prop | mk : p → Q p` and `T : Prop | seed | node : Q (Q T) → T` have a finite public presentation. The raw tagged inner witness and the value stored as a proof field have different representations. For `TwoStepP (F : Prop → Prop) (P : Prop)` with nil and cons of `F P` and `TwoStepP F P`, the two views of `TwoStepP (TwoStepP (fun Y => Y)) T` have the same earlier declaration rank.

At fixed X, the inner cons needs X and an inner tail; the outer cons needs an inner value and an outer tail. Separate formation evidence records both even though each inhabited major is ∅. These examples describe a certificate for particular clauses. General coverage of successful temporary-block admission at zero is open (`NI`, `Checker/Value/Check.lean`).

## Which declaration checks carry mathematical content?

The stock and leap columns refer to `src/kernel/inductive.cpp` (stock Lean `v4.36.0-rc2`) and `kernel/src/inductive.rs`. A source checker also owes fidelity to the submitted public operations. The positive model consumes evidence on the installed positional block.

### Uniform levels/parameters and fixed recursive indices

- **Stock Lean (`src/kernel/inductive.cpp`):** `check_uniform_ind_occs`, `check_inductive_types`, `is_valid_ind_app`
- **Leap (`kernel/src/inductive.rs`):** `uniform`, `ind_app`, `check_ctor_params`, `check_type_formers`, `check_ctor`
- **Role in consistency:** The primary operator fixes p. Global transfer needs locality at the auxiliary targets selected by primary recursive fields. Source uniformity is also checked in phantom arguments. Earlier index domains need no independence proof for the data model. Predecessor scope of the actual keys still matters (`NI`, `NM`).

### Strict positivity of all specialized fields, including recursive Π-domains

- **Stock Lean (`src/kernel/inductive.cpp`):** `check_positivity`, `check_constructors`, `replace_if_nested`
- **Leap (`kernel/src/inductive.rs`):** `positive`, `check_ctor`, `Nested::replace`, `Nested::add_auxiliary`
- **Role in consistency:** A positivity or equivalent formation witness is needed. Neg/B, Cont/C and the D example separate it from checking field types or a variance sign. The temporary tests provide the local shape; passing that shape to public clauses is conditional on typed restoration. Both scan copied mutual siblings too. The set proof consumes the clauses of the views actually certified, including every field of those views.

### Independent fields and field exchange

- **Stock Lean (`src/kernel/inductive.cpp`):** `check_positivity`, `check_constructors`, `replace_if_nested`
- **Leap (`kernel/src/inductive.rs`):** `independent`, `check_ctor`
- **Role in consistency:** The W bound replaces earlier child locals when evaluating ordinary and branching domains. The source generator separately owes the typed forward and inverse field exchanges, including their action on result keys, minors and the computation rule (`NI`, `lab/ideas/kernel-soundness/kernel-end-statement-leap.md` (`toMeta`, `toLean`)).

### Full-field sort bound and common temporary result universe

- **Stock Lean (`src/kernel/inductive.cpp`):** `check_inductive_types`, `check_constructors`
- **Leap (`kernel/src/inductive.rs`):** `check_type_formers`, `check_ctor`, `Nested::check_container_levels`
- **Role in consistency:** Uniformly bound stored bodies and branching domains at the primary universe. Homogeneous positive valuations suffice for the common-level part; the model also allows smaller positive states and constructor-free states of other levels. Erased-primary formation is deferred (`NI`).

### Container index-level descriptor agreement

- **Stock Lean (`src/kernel/inductive.cpp`):** Earlier constructor/indices specialized in `replace_if_nested`; no separate descriptor comparison here
- **Leap (`kernel/src/inductive.rs`):** `check_type_formers`, `Nested::add_auxiliary`, `Nested::check_container_levels`
- **Role in consistency:** The installed earlier head takes its actual parameters and indices. Primary key tuples need an ambient bound and the same public keys must survive restoration. The body bound does not compare numerical index-level descriptors (`NI`).

### Large elimination, relevance, structure η

- **Stock Lean (`src/kernel/inductive.cpp`):** `elim_only_at_universe_zero`
- **Leap (`kernel/src/inductive.rs`):** `eliminates_only_into_prop`
- **Role in consistency:** Restrict observing proof fields and prove any singleton recovery used. Homogeneous nonempty views give (M6); the temporary multi-type Prop restriction is sufficient. A blanket declaration-time small eliminator at all instances of a possibly-zero nonsingleton is stronger than the use-time guard. Structural selectors require the field-specific projectability derivation even at an earlier container.

### Chronology, public instantiation and scoping

- **Stock Lean (`src/kernel/inductive.cpp`):** `is_nested_inductive_app`, `replace_if_nested`, `environment::add_inductive`
- **Leap (`kernel/src/inductive.rs`):** `Nested::check_occurrences`, `Nested::replace`, `generate_nested`
- **Role in consistency:** Use the earlier installed head at its actual parameters and well-typed family-only templates. Stock checks the phantom arguments too late for this discipline. Leap enforces the original formers-only scope. That does not by itself transport a temporary field conversion to the public stage.

### Finiteness, duplicate matching, cycles and own-prefix restriction

- **Stock Lean (`src/kernel/inductive.cpp`):** Discovery and reuse of specialized groups in `replace_if_nested`
- **Leap (`kernel/src/inductive.rs`):** `Nested::has_own_prefix`, `Nested::group_order`, called in `generate_nested`
- **Role in consistency:** The positional model needs closure, typed specialization and correct public identification. Repeated labels can have distinct motives. Ordering groups and excluding certain public self-applications can constrain source discovery without appearing as hypotheses of this set theorem (`NI`, `NM`).

### Post-hoc checks of restored declarations/rules, IH generation and ordering

- **Stock Lean (`src/kernel/inductive.cpp`):** `environment::add_inductive` (restored declaration and recursor checks)
- **Leap (`kernel/src/inductive.rs`):** `Nested::restore_recursors`, `check_restored`, `restored_types`, `generate_nested`
- **Role in consistency:** The generator must identify the installed recursor, RHS and order with the certified calculus. Checking the two sides have the same type does not ensure the requisite field is returned. A correct certified generator need not recheck that canonical RHS. Completeness or injectivity of IH slots is unnecessary, but correct typing and descent/evidence for every chosen slot remain essential.

### Public formation correspondence and erased leastness

- **Stock Lean (`src/kernel/inductive.cpp`):** No certificate in `environment::add_inductive`
- **Leap (`kernel/src/inductive.rs`):** No certificate in `generate_nested`
- **Role in consistency:** The positive positional verifier checks all public formation fields directly. Relating the submitted source rows to those installed operations remains open. At zero the separate paper construction also needs induction evidence after erasure (`NS`, `NM`).

## Soundness and consistency

**Environment induction (mechanised).** Extend the actual predecessor model one entry at a time. On an ordinary inductive retain `SetSmall` and its native model; on a genuinely nested inductive use the nonzero view-count guard, `InductiveBlockWF` and `NestedSupported`. Store the new public rules and constructor laws for all later uses.

The quotient step requires the original modeled Eq block at the selected earlier head. Rule soundness at the endpoint makes an inhabitant of `Expr.falseTy` a member of ∅. `Env.Con` states that some closed well-formed type is uninhabited (`SetSemantics/Consistency/Environment.lean`, `SetSemantics/Consistency/Extension.lean`, `NM`, `Typing/Env/Defs.lean`, `SetSemantics/Soundness.lean`).

**Two positional corollaries (mechanised).** For a successful `checkDecls` from the empty array on an axiom-free list, the returned array denotes a well-formed consistent environment. The classical variant accepts an axiom-free suffix from any array *already denoting* the fixed seven-entry `ClassicalEnv.E`.

Both use the default empty accelerator. The seven entries are Eq, the quotient entry, Iff, Nonempty, then the axioms for quotient soundness, propositional extensionality and classical choice. The general consistency theorem starts from the actual classical model and a genuine supported axiom-free extension; the empty-start theorem uses the empty model directly.

No library loader or real prelude instance of the denotation hypothesis follows (`Builtin/Env.lean`, `SetSemantics/Consistency/Main.lean`, `Checker/Value/CheckSound.lean`).

**Open — consistency for a real prelude.** Apply the model fold to the **realised prefix in declaration order** (`lab/ideas/kernel-soundness/kernel-end-statement-leap.md` §1.4). Supply a model of its exact fresh or loaded seed. Identify public roles, actual types and level substitutions in the current predecessor; obtain support for each non-axiom and preserve predecessor atoms.

At every new safe axiom supply an inhabitant of its actual type at every ground valuation in the model built so far. Real `Init.Prelude` declares `Quot.sound` and `Classical.choice`, and `Init.Core` declares `propext`. The public quotient primitives `Quot`, `Quot.mk`, `Quot.lift`, `Quot.ind` correspond to one logical quotient entry linked to canonical Eq.

Interpret them by classes of the equivalence closure of the relation, the class of a representative, the compatible lift and the erased induction proof, with the specified Prop erasure. Of the three axioms, quotient soundness follows because related elements have equal classes, propext because an actual Iff witness identifies the two truth sets, and choice because modeled Nonempty supplies existence of a member to choose.

The generic validity lemmas require those specific head roles and formulas under transport (`SetSemantics/Quotient.lean`, `SetSemantics/Consistency/Extension.lean`, `SetSemantics/Consistency/Axioms.lean`, stock `src/Init/Prelude.lean`, `src/Init/Core.lean`).

An `Init.Prelude` export from Lean 4.34.1 (`lean4export` 3.1.0) contains the four quotient records (`Quot`, `Quot.mk`, `Quot.lift`, and `Quot.ind`), safe axiom records for `Quot.sound`, `Classical.choice`, and `sorryAx`, and the `Bool` block with its nullary constructors `Bool.false` and `Bool.true`, while omitting `propext`.

In a realised prefix E with these heads and the stated safe axiom, every closed `t : Sort l` in the empty level context has a closed inhabitant `sorryAx.{l} t Bool.false`. In particular `sorryAx.{0} Expr.falseTy Bool.false` inhabits `∀ P : Prop, P`. Thus `E.Con` is false and E cannot receive the required model even if no theorem uses the axiom (`Syntax/Expr.lean`, `Typing/Defs.lean`, `Typing/Env/Defs.lean`, stock `src/Init/Prelude.lean`).

**Open — restriction to a library fragment.** Prove consistency of a smaller E′ embedded in E in declaration order. Close the selected declarations transitively under dependencies of their submitted types and bodies before erasure, including the implicit heads and rules their derivations use.

For example, `opaque bad : False := sorryAx.{0} False Bool.false` installs only `Entry.opaque False`, as would a theorem with that proof. Pruning the installed entries by occurrences would keep the conclusion and lose its witness.

Realise a qualifying dependency-closed part (`DependencyClosed`, `StandardAxioms`) and apply the per-part consistency theorem (`lab/ideas/kernel-soundness/kernel-end-statement-leap.md` §1.4, clause 4) to its own modelled seed and supported extension, with witnesses for all retained axioms.

For a selection without such a cut, a certified restricted replay or a strengthening theorem must produce the smaller typed history and its order-preserving embedding. The positional corollaries above cover supported axiom-free suffixes of their stated bases (`Typing/Env/Defs.lean`, `SetSemantics/Consistency/Environment.lean`, `Checker/Value/CheckSound.lean`, `lab/ideas/kernel-soundness/kernel-end-statement-leap.md` §1.4).

**Verification scope.** Stock's `Test (p : Nat → Prop) : Nat → Prop` has a constructor premise `Test p 3 ∧ p 2` and generated recursors for both the predicate and the conjunction. It is a homogeneous, genuinely nested Prop block. Predicates nested through ∧ or ∃, and polymorphic nested blocks whose result can be zero, are outside the positive-primary theorem.

The positional check also declines particular spellings: for an earlier `Arr (n : Nat) (A : Type) : Type`, the first parameter in `Arr 3 T` can be a raw numeral, or in `Arr s.n (T s)` a primitive projection from an outer structure parameter s. Both need family-only inference, which declines `.natLit`, `.strLit` and `.proj`.

The clean-field fast path can accept a literal-bearing independent ordinary field by earlier typing; a primitive projection fails the syntactic absence test there too. Stock tests and source examples in this section refer to stock Lean 4.35.0 (`tests/elab/indPredRecursion.lean`, `Checker/Value/NoRec.lean`, `Checker/Value/Check.lean`, `Checker/Value/Test.lean`).
