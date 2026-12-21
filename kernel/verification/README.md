# Kernel correctness proof

`leap-kernel` has a machine-checked Lean 4.36.0 proof of soundness and consistency for its typed checking engine, with zero admitted proof steps (`sorryAx`) in either end theorem or anywhere in the proof library.

The proof establishes a three-step chain:

- **Soundness:** Under documented host and caller assumptions, every safe declaration the Rust checking engine accepts (and does not roll back) is derivable in [metalean](https://github.com/intgrah/metalean)'s typing rules.
- **Set-theoretic model:** Under the same documented assumptions plus inaccessible cardinals (Metalean's inaccessible-cardinal axiom), when every accepted safe axiom is one of Lean's three standard axioms, [`Leap.Statement.kernel_consistent`](refinement/layered/Layered/Theorem.lean) exports a set-theoretic model (`HasSetModel`) of the accepted environment in which every derivable closed typing and equality judgment holds, so every proposition proved in that environment is true there, not just consistent.
- **Consistency:** Under those same conditions, the accepted environment is consistent and cannot prove `False` ($\forall P : \mathrm{Prop},\, P$). Even when other declarations use `sorryAx`, every dependency-closed part using only the standard axioms remains consistent (`Leap.Statement.kernel_sound`).

The proof covers the typed kernel interface that the Leap toolchain calls. The standalone `lean4export` NDJSON reader and its export checking path, used to compare with other checkers and in the regression suite, sit outside it.

Leap's elaborator, error recovery (which can install a named axiom in place of a rejected proof), unsafe and partial definitions, completeness, performance, termination, and release-binary matching also sit outside scope. See [Assumptions and evidence](ASSUMPTIONS.md) for the full trust boundary and how to inspect a build.

## Headline theorems

The single-session theorems in [Theorem.lean](refinement/layered/Layered/Theorem.lean) cover one process running the extracted Rust checking engine:

```lean
theorem kernel_sound (b : BuildIdentity) (host : StdLibAndImagePremises b) :
    AdmitsAcceptingAndRejectingRuns (Runs b) ∧
    ∀ (tr : Transcript), Runs b tr → SoundTranscript tr

theorem kernel_consistent (b : BuildIdentity) :
    ∀ (tr : Transcript), Runs b tr → ConsistentTranscript tr
```

Both theorems assume the host and caller rules inside `Runs b`, and `kernel_sound` additionally takes `StdLibAndImagePremises b` (pinning the build to the extracted Rust image and modeled library laws, used for the non-vacuity witness):

- **Non-vacuity:** the engine admits both an accepting run and a rejecting run.
- **Sound transcripts (`SoundTranscript`):** at every prefix of a run, all settled safe declarations are realized by a well-formed metalean environment that justifies inspections and positive query answers, and every dependency-closed part using only the three standard axioms is realized by a well-formed, consistent environment even if other declarations use `sorryAx`.
- **Whole-environment consistency and set-theoretic model (`ConsistentTranscript`):** at every prefix and on every input, if every accepted safe axiom is one of Lean's three standard axioms (`propext`, `Quot.sound`, `Classical.choice` at their standard types), the accepted declarations are realized by a well-formed environment with no closed term of type `∀ P : Prop, P` (`Consistent`) and a Metalean set-theoretic model (`HasSetModel`, relative to Metalean's inaccessible-cardinal axiom):

```lean
def HasSetModel {ζ : Sigs} (E : Env ζ) : Prop :=
  ∃ m : Env.Model.{0} E,
    ∀ {ℓ : Nat} {e₁ e₂ T : Expr ζ ℓ 0}, E[.nil] ⊢ e₁ ≡ e₂ : T →
      ∀ ls : Fin ℓ → Level 0,
        m.atoms[![]]⟦e₁{ls}⟧ = m.atoms[![]]⟦e₂{ls}⟧ ∧
        m.atoms[![]]⟦e₁{ls}⟧ ∈ m.atoms[![]]⟦T{ls}⟧
```

The multi-process companions in [MultiProcessTheorem.lean](refinement/layered/Layered/MultiProcessTheorem.lean) lift both results to a family of processes sharing committed module sections and bootstrap snapshots:

```lean
theorem kernel_sound (b : BuildIdentity) (host : StdLibAndImagePremises b) :
    KernelSoundConclusion b

theorem kernel_consistent (b : BuildIdentity) (host : StdLibAndImagePremises b) :
    ∀ (F : List Transcript) (W : ArtifactProvenance F),
      (∀ (k : Nat) tr, F[k]? = some tr → Runs b (UsedSnapshotWrite W k) tr) →
      ConsistentFamily F W
```

Whenever every imported module section and loaded snapshot matches the bytes of an earlier commit or write by the same build, every process transcript is sound and consistent under the same rules, with the sole explicit alternative of a BLAKE3 collision between two distinct committed kernel sections anywhere in the family.

## Layers

$$\text{Rust source} \xrightarrow{\text{Charon + Aeneas}} \text{Extracted Lean} \xrightarrow{\text{Refinement}} \text{metalean rules} \xrightarrow{\text{Set model}} \text{Truth \& Consistency}$$

| Layer | Role | Location |
| --- | --- | --- |
| **Rules** | Lean's idealized typing rules in metalean, extended with nested inductive blocks and generalized structure eta | [metalean](metalean/Metalean) |
| **Metatheory** | Diagonal definitional inversion, unique typing, weak-head subject reduction, and set-theoretic model soundness and consistency | [metalean](metalean/Metalean) |
| **Lean value kernel** | Value-based specification kernel in Lean, proved sound against the metatheory's contract | [Checker/Value](metalean/Metalean/Checker/Value) |
| **Refinement** | Aeneas translation of the Rust crate into Lean and end-to-end proofs at Leap's typed kernel interface | [refinement](refinement) |

The Lean value kernel is a proof device, not a checker to run: it needs no speed and no input format of its own. It mirrors the Rust kernel's evaluation strategy (values, closures, and result reuse) without its memory representation, so its lemmas match the shape the Rust postconditions need. The Rust kernel is not proved to simulate it (the two may choose different reductions, and the Rust kernel's caches have no counterpart in it), and its prototype `lean4export` reader sits outside the soundness theorems.

The kernel is written to fit the proof, not the other way round: the proof defines what a sound kernel must check, and checks shown unnecessary are removed from the engine.

## Theory

Mario Carneiro's [Lean4Lean](https://arxiv.org/abs/2403.14064) ([digama0/lean4lean](https://github.com/digama0/lean4lean)) poses three numbered conjectures for its typing judgment (unique typing, definitional inversion, and strengthening) and notes that nested inductive types and structure eta made Carneiro's 2019 Lean 3 soundness proof no longer directly applicable.

Upstream [metalean](https://github.com/intgrah/metalean) (copied at `8b370d94`) scaled the domain-theoretic method of *Definitional Inversion, Without Normalisation* ([arXiv:2607.13662](https://arxiv.org/abs/2607.13662)) to an idealized Lean calculus with universe polymorphism, proof irrelevance, quotients, single-sort large-elimination structure eta, and non-nested mutual inductives. It proved diagonal definitional inversion, unique typing, weak-head subject reduction, and set-model consistency (assuming inaccessible cardinals), all with zero `sorry`s.

Building on upstream metalean with zero `sorry`s, Leap adds a substantial extension of the domain-model soundness proof and set-theoretic consistency model to cover nested inductive types across `Type u`, `Prop`, and polymorphic `Sort u`.

Leap also generalizes structure eta (across `Sort u` and non-recursive mutual blocks) and adds relative model soundness for standard-axiom fragments. Upstream's inversion and unique-typing proofs carried over almost unchanged, while weak-head subject reduction was extended to the new reduction rules.

Within metalean's calculus, this gives proved counterparts of Lean4Lean's unique-typing conjecture and of the two diagonal parts of its definitional-inversion conjecture, plus a mechanized set-theoretic consistency proof covering supported nested inductives and generalized structure eta.

### Set-theoretic model

In [`Metalean.model_sound`](metalean/Metalean/SetSemantics/Consistency/RelativeSoundness.lean), every closed typing derivable in a well-formed environment with a set model holds at every ground universe instantiation, and `Expr.falseTy` is uninhabited:

```lean
theorem model_sound {ζ : Sigs} {E : Env ζ} (hE : EnvWF E) (m : Env.Model.{u} E) :
    E.Con ∧ (¬ ∃ e : Expr ζ 0 0, E[.nil] ⊢ e : Expr.falseTy) ∧
    ∀ {ℓ : Nat} {e T : Expr ζ ℓ 0}, E[.nil] ⊢ e : T →
      ∀ ls : Fin ℓ → Level 0, m.atoms[![]]⟦e{ls}⟧ ∈ m.atoms[![]]⟦T{ls}⟧
```

The general form [`Metalean.soundness`](metalean/Metalean/SetSemantics/Soundness.lean) proves the same for open typings and typed equalities under every valuation satisfying the context. Because `Sort 0` denotes the two-element set of truth values, an inhabited proposition literally denotes true in the model.

Assuming a strictly increasing infinite sequence of inaccessible cardinals (`Cardinal.exists_inaccessibles`), `Metalean.classical_model_exists_setSupported` extends any model along a well-formed sequence of declarations whose inductive blocks are supported and whose axioms are limited to `propext`, `Quot.sound`, and `Classical.choice` (or already provable). `Leap.Statement.kernel_consistent` (and `Leap.Statement.MultiProcess.kernel_consistent`, with its BLAKE3-collision alternative) export such a model directly via `HasSetModel`, while `kernel_sound`'s consistency proof constructs such a model for each accepted dependency-closed part using only those axioms.

### Inductive coverage and open questions

Neither end theorem carries a support premise on inductive declarations: the refinement bridge proves that every safe inductive block accepted by Leap's Rust engine satisfies metalean's support predicate, so every accepted safe inductive block is covered by the consistency theorem.

The known cases where Leap's inductive admission checks decline or reject a safe declaration that stock Lean 4.36 accepts are narrow corner cases, none of which occur in Init, Mathlib, Aeneas, CompPoly, or CompStark:

- Constructor fields whose positivity relies on a head recursor, projection, or quotient reduction rather than beta, zeta, or delta alone (listed in [deviations.tsv](../tests/deviations.tsv)).
- Nested blocks triggering Leap's ordinary-group cycle or own-prefix guards, its auxiliary index-level check, or (only for `Prop`/`Sort u` blocks nesting through an already-nested container) its zero-rank check.
- Raw declarations relying on stock's late checking of constructor parameter domains or dropped nested parameters in an environment that already contains the new constructors and recursors.

Outside the proof: strengthening has no counterpart in upstream metalean or this fork, off-diagonal no-confusion (such as `Sort` vs `forallE`) is not stated as a separate lemma, and neutral/spine inversion, Church-Rosser (bypassed by domain semantics), termination, normalisation, and completeness are not proved. See [REFERENCE.md](REFERENCE.md) for exact metatheory theorem names, source files, and inductive guards.

### Relation to other verified checkers

Formally verified Lean 4 kernels follow two main proof strategies (see also [kernel/README.md](../README.md#relation-to-other-verified-checkers)). One line of work, [con-leche](https://github.com/leanprover/con-leche) and its ports ([con-ron](https://github.com/leanprover/con-ron), [con-agua](https://github.com/leanprover/con-agua), and [con-panqueque](https://github.com/flamingoponderado/con-panqueque)), proves directly that accepted declarations have a set-theoretic model, bypassing an abstract typing judgment.

Those checkers also verify their `lean4export` parser over the input bytes (with file reading and worker scheduling assumed or left to a small trusted driver or harness), and `con-agua` verifies its emitted x86-64 assembly under Kraken semantics to remove `rustc`/LLVM and the Lean runtime from its trusted base.

The second approach, pioneered by [Lean4Lean](https://github.com/digama0/lean4lean) and [metalean](https://github.com/intgrah/metalean), verifies a checker against a formal typing judgment and its metatheory. `leap-kernel` builds directly on metalean, extends its metatheory and set model to nested inductives and generalized structure eta, and puts that proof on a fast production kernel in safe Rust that checks real projects such as Mathlib.

## Extraction and trusted code base

The refinement proof translates the `leap-kernel` Rust crate into Lean 4.36.0 using zkSecurity's forks of Charon and Aeneas. Charon extracts `rustc` MIR into LLBC for Aeneas and for Leap's opaque-source checks, plus a second drop-elaborated MIR pass for guard-drop and staging-lock checks. Aeneas translates that LLBC into Lean definitions against `Aeneas.Std`.

| Component | Pin |
| --- | --- |
| Rust (for Charon) | `nightly-2026-09-17` (`rustc 1.100.0-nightly`, with `rustc-dev`, `llvm-tools`, `rust-src`, `miri`) |
| Charon | [zksecurity/charon-pp](https://github.com/zksecurity/charon-pp) at `90d3f8dc4cce1bfc0be93af508ead6afee833492` (`charon 0.1.308`, 5 commits over upstream) |
| Aeneas | [zksecurity/aeneas-pp](https://github.com/zksecurity/aeneas-pp) at `9197b3f6554f9e376013ce15a65cf3917d6ff401` (134 non-merge commits over upstream) |
| Lean + Mathlib | `v4.36.0` (root manifest overrides `aeneas-pp`'s standalone `v4.36.0-rc2` pin) |

**`rustc`, `charon-pp`, `aeneas-pp`, and `Aeneas.Std` remain in the trusted code base.** Neither Charon nor Aeneas is formally verified, so an extraction bug or an unsound `Aeneas.Std` model could break correspondence between the compiled binary and the proved Lean image. Five controls narrow this surface without removing the tools from the trusted base:

- **Opaque call preservation:** `aeneas-pp` removes the duplicate-call merging pass, and every extraction runs a two-read control test confirming repeated identical opaque calls stay distinct monadic binds.
- **Micro-pass audit:** [REPRODUCE.md](aeneas/REPRODUCE.md) §5 documents a static audit of all 62 pass-list entries and post-list stages in `aeneas-pp` under Leap's extraction flags.
- **Drop, lock, and opaque-source checks:** the translation script checks drop-elaborated MIR for guard drops, staged drops, and staging locks, and checks LLBC against opaque-source rules with control tests.
- **Release codegen parity:** both Charon passes run with `-Cdebug-assertions=no` and `-Coverflow-checks=no`, matching release builds.
- **Verbatim output and digests:** generated Lean files are copied with no post-extraction rewrites, checked against external templates, and stamped in `Generated.stamp` with sources, `translate.sh`, and generated-file digests. `audit/check-image.py` recomputes those three digests and separately checks the linked ABI fingerprint against `FunsExternal.lean` (see [REFERENCE.md](REFERENCE.md) for the script and file list).

To reproduce the extraction after installing the pinned toolchain and building `charon-pp` and `aeneas-pp`:

```bash
(cd kernel/verification/refinement && lake env true)
CHARON=/path/to/charon AENEAS=/path/to/aeneas kernel/verification/aeneas/extract-refinement.sh
git diff --exit-code HEAD -- kernel/verification/refinement/generated/Kernel/
python3 -I kernel/verification/audit/check-image.py HEAD
(cd kernel/verification/refinement && lake build)
```

After replacing the generated kernel files and stamp, `extract-refinement.sh` also refreshes the closure inventory and generated host files (`pagekinds`, `instructions`, `rules`, `bodies`, `boundary`, `pure`) and regenerates `TwinPagesRelCore.lean` and `TwinPagesRel.lean` at the 20,000-heartbeat budget. The post-build audit (`audit/run.sh` via `audit/fixtures/pages-rel.py`) reruns `scripts/gen_pages_rel.lean` at 20,000 heartbeats and fails if either committed file differs byte for byte.

See [REPRODUCE.md](aeneas/REPRODUCE.md) for the full extraction instructions and micro-pass audit.

## Checking the proof and audit

From `kernel/verification/refinement/`:

```bash
lake build LeapRefinement Layered ReleaseAudit
lake env lean -DmaxHeartbeats=20000 scripts/end_walk.lean
bash ../audit/run.sh OUT ""
```

- **Axiom and sorry audit:** `ReleaseAudit` and `scripts/end_walk.lean` check every theorem across the proof libraries against the permitted library boundary and confirm zero `sorryAx` dependencies.
- **Pinned statement manifest:** the build compares elaborated types, predicate bodies, and constructor fields reachable from exported claims against the reviewed manifest (`audit/contracts/expected.tsv`), catching unintended statement drift.
- **Independent replay and negative fixtures:** `audit/run.sh` runs prebuild integrity checks (`check-image.py`, import checks, statement-file checks), `lake build`, negative audit fixtures, and `leanchecker --fresh` replay.
- **Release coverage:** production coverage helpers verify supplied call lists against the modeled session and multi-process alphabets, while [release consumer inventories](consumer-inventory/README.md) pair compiler captures with executable digests. See [REFERENCE.md](REFERENCE.md) for registered audit claims and library boundaries, and [Assumptions and evidence](ASSUMPTIONS.md) for applying the theorems to a shipped build.

## Design notes

Paper proofs and architecture notes live under [lab/ideas/kernel-soundness/](../../lab/ideas/kernel-soundness):

| Document | Topic |
| --- | --- |
| [Metatheory of nested inductives](../../lab/ideas/kernel-soundness/nested-inductive-metatheory.md) | Extending metalean's rules and domain model to nested inductive blocks |
| [The calculus boundary](../../lab/ideas/kernel-soundness/calculus-boundary.md) | Which Lean features live in the calculus vs what the kernel translates away |
| [The kernel contract](../../lab/ideas/kernel-soundness/kernel-contract.md) | Operation obligations, cache invariants, and checks proven removable |
| [A set model for nested inductive blocks](../../lab/ideas/kernel-soundness/nested-inductive-consistency.md) | Positivity and universe conditions for nested inductive consistency |
| [Admission of inductive blocks and quotients](../../lab/ideas/kernel-soundness/inductive-admission.md) | Step-by-step specification of inductive and quotient admission checks |
| [The end statement](../../lab/ideas/kernel-soundness/kernel-end-statement-leap.md) | Full specification of `kernel_sound`, `kernel_consistent`, and their multi-process companions |
| [Production applicability](../../lab/ideas/kernel-soundness/production-applicability.md) | Call-boundary and release-coverage conditions for shipped Leap builds |
| [Trusted base and assumptions](../../lab/ideas/kernel-soundness/stateful-layer-premises.md) | Detailed inventory of modeled libraries, host rules, and axioms |
