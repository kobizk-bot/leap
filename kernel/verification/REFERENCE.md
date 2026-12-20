# Verification reference

Detailed theorem names, registered audit claims, library boundaries, and extraction scripts referenced from [README.md](README.md).

## Metatheory theorems and files

Upstream [metalean](https://github.com/intgrah/metalean) is copied at `8b370d94471efbf806ea2027ccc08d4e5271d47d` and extended in place under `kernel/verification/metalean/Metalean/`.

| Result | Key declarations | Source files |
| --- | --- | --- |
| **Diagonal definitional inversion** | `TypeEq.sort_inj`, `TypeEq.forallE_inj`, `Defeq.ind_inj`, `TypeEq.quot_inj` | `Metatheory/Injectivity.lean`, `Semantics/Inversion.lean` |
| **Unique typing** | `Defeq.uniqTy`, `TypeEq.sort_uniq` | `Metatheory/Unique.lean` |
| **Weak-head subject reduction** | `WHRed.defeq`, `WHRed.klike_defeq` (extended to auxiliary nested iota, K-like auxiliary, and structural-container eta-iota) | `Metatheory/SubjectReduction.lean` |
| **Domain-model soundness lift** | Two-pass `.noRec`-then-`.all` soundness lift and independent-ceiling rank induction | `Semantics/Soundness.lean`, `Semantics/Syntax/Rank.lean` |
| **Generalized structure eta** | Extension from upstream single-sort `LargeElim` structure eta to `Sort u` and non-recursive mutual blocks | `Syntax/Structure.lean` |
| **Set-theoretic model** | `Metalean.soundness`, `Metalean.model_sound`, `Metalean.classical_model_exists_setSupported`, `Metalean.consistency`, `Cardinal.exists_inaccessibles`, plus `Nat ≃ ℕ` transfer | `SetSemantics/Soundness.lean`, `SetSemantics/Consistency/{Main,RelativeSoundness,Builtin/Nat}.lean`, `SetTheory/Cardinal/Inaccessible.lean` |
| **Inductive set-model support** | `Entry.SetSupported` (ordinary `SetSmall` and genuinely nested blocks) and `Inductive.NestedSupported₀` (nested blocks at both positive and vanishing levels, including `Prop`, `Sort u`, and `imax`), with nested set-model constructions | `SetSemantics/Consistency/Extension.lean`, `Typing/NestedSupported.lean`, `SetSemantics/Consistency/{NestedInductive,NestedModel,NestedZero,PropInd}.lean` |
| **Refinement inductive bridge** | `Model.block_supported` (proves `Entry.SetSupported` for every safe inductive block accepted by the Rust engine) | `refinement/theory/Model/Inductive/BlockSupport.lean` |

Other metatheory and admission details:

- **Inductive admission guards:** Narrow stock-accepted corner cases declined or rejected by Leap are guarded by `group_order`, `has_own_prefix`, `check_container_levels`, and (only for `Prop`/`Sort u` blocks nesting through an already-nested container) `check_zero_rank` (alongside constructor fields whose positivity relies on a head recursor `ι`, projection, or quotient reduction). Normalisation does not hold for full Lean's combination of definitional proof irrelevance and `Acc.rec`.
- **Prototype Lean value-kernel reader:** `Raw.lean`, `RawSound.lean`, and `Admission.lean` under `Metalean/Checker/Value/` tested admission rules against real `lean4export` declarations and sit outside the end theorems.
- **Refinement structure:** Each extracted function of the evaluator and checker gets a postcondition stated in metalean's rules (a successful check constructs a typing of the submitted syntax), operations with a total reference function are proved equal to it, and the call shell is simulated on a journal of its events.

## End-theorem dependency closure and registered audit claims

The session soundness theorem (`SoundTranscript`) uses `DependencyClosed`, and the multi-process soundness theorem (`SoundProcessTranscript`) uses `MultiProcess.DependencyClosed`. If a part contains a quotient type, `MultiProcess.DependencyClosed` also requires it to include every inductive block in the accepted list that declares `Eq` or a numbered copy of `Eq`. Both require `StandardAxioms` and give a possibly different well-formed, consistent environment for each qualifying sublist even when the larger environment contains `sorryAx`.

The `Layered` root imports [audit/ReleaseAudit/Claims.lean](refinement/audit/ReleaseAudit/Claims.lean), which registers public claims with `#audit_export` (the audit checker also supports `#audit_conditional` for `conditional` manifest rows, while `Claims.lean` registers only `#audit_export` claims):

| Registered claim (`Claims.lean`) | Scope |
| --- | --- |
| `nested_transaction_trace` | Conditional soundness preservation given a nested checkpoint and rollback trace |
| `footprint_relative_soundness_and_consistency` | Relative model soundness and consistency for a restricted footprint, given a seed model and `PreModeledOn` (covering standard axioms, provable types, or types inhabited in every predecessor model) |
| `Layered.Check.kernel_consistent` | Model-layer consistency claim (distinct from `Leap.Statement.kernel_consistent`) |
| `two_process_commit_import_witness` | Two-process module commit and import witness |

## Audit libraries, manifest, and production coverage

- **Library axiom audit:** [ReleaseAudit.lean](refinement/audit/ReleaseAudit.lean) runs the library axiom audit last, after importing all the other default targets, including `SessionTheory` and `TransferProofs`. The gate compares the audited modules, including `ReleaseAudit` itself, with the Git import closure of Lake's default targets. It checks their theorems against [Boundary.lean](refinement/audit/ReleaseAudit/Boundary.lean) and rejects missing module coverage, unlisted theorem dependencies, introduced axioms outside `Kernel` and `KernelModel`, and theorems reaching `sorryAx`.
- **Elaborated claim report:** Each audited claim prints its elaborated type, named inputs, axiom dependencies, and host call sites. `export premise` marks a caller-supplied proposition, `export input` marks a data argument, paths such as `export.left` and `export.witness` locate binders in conjuncts and existentials, and `constructor` lines identify inputs and premises attached to specific trace or evidence constructors.
- **Manifest comparison:** The manifest walk follows arguments inside quantifiers, containers, and higher-order inputs, writing the computed manifest to `.lake/build/release-audit/expected.tsv`. Inspect its diff against the reviewed [audit/contracts/expected.tsv](refinement/audit/contracts/expected.tsv) before updating an expectation.
- **Production coverage helpers:** `inventoryModeled_iff` ([Coverage.lean](refinement/audit/ReleaseAudit/Coverage.lean)) checks supplied entry lists against the session alphabet (`Call`), and `inventoryModeledM6_iff` ([DagCoverage.lean](refinement/audit/ReleaseAudit/DagCoverage.lean)) checks supplied entry lists against `MultiProcess.Call` plus the exempt `snapshot::path` helper. Neither establishes list completeness or executable identity, and neither adds a release premise.

## Extraction files and verification scripts

| Artifact or script | Role |
| --- | --- |
| `Kernel.Types`, `Kernel.Funs` (`Types.lean`, `Funs.lean`, `TypesExternal_Template.lean`, `FunsExternal_Template.lean`), `Monotonicity.lean` | Four verbatim generated Lean files copied by `extract-refinement.sh` into `refinement/generated/Kernel/` plus support file `Monotonicity.lean` (digested alongside `Types.lean` and `Funs.lean` by `generated-digest.sh`), with reviewed external models in `TypesExternal.lean`, `FunsExternal.lean`, and `models/KernelModel/` |
| `aeneas/translate.sh` | Verifies the 7-to-40-character revision prefixes from `aeneas -version` (against `lakefile.toml`; `lake-manifest.json` records the same pin) and `charon version` (against `charon-pin` in that checkout), runs Charon (`charon cargo --mir elaborated` and LLBC) and Aeneas (built with `opam` and `make setup-charon` rather than `flake.nix`) |
| `aeneas/extract-refinement.sh` | Runs `check-two-read-control.sh`, calls `translate.sh`, copies generated files verbatim, checks templates via `check_external_templates.py`, and writes `Generated.stamp` using `generated-digest.sh` |
| `check-guard-drops*`, `check-staged-drops*`, `check-staging-lock*` | Drop-elaborated MIR checks executed by `translate.sh` |
| `check-opaque-sources.py`, `check-opaque-mapped-control.sh` | LLBC opaque-source check (with control test) and mapped-opaque control check |
| `PureMicroPasses.ml`, `PureMicroPassesGeneral.ml` | `aeneas-pp` removes `simplify_duplicate_calls` from `PureMicroPasses.ml` (leaving the unreferenced definition in `PureMicroPassesGeneral.ml`) |
| `audit/check-image.py` | Recomputes the sources, `translate.sh`, and generated digests against `Generated.stamp`, `selection.txt`, `extractedImage`, and separately checks the linked ABI `flat.fingerprint` against `FunsExternal.lean` |
| `audit/check-closure-stamp.py` | Verifies `refinement/inventory/m1-closure.stamp` |
