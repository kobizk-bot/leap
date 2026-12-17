# Kernel correctness proof

The goal is a machine-checked theorem about the Rust code of `leap-kernel` as Leap calls it: every safe declaration it accepts through its entry points is derivable in Lean's typing rules, relative to explicitly stated premises for what the process did not check itself (imports and snapshots). Separately, those rules are consistent. The kernel is written to fit the proof, not the other way round: the proof says what a kernel must check, and checks it shows to be unnecessary are removed from the kernel.

[Assumptions and evidence](ASSUMPTIONS.md) explains what the theorems say, what a release needs to establish, and how to inspect the evidence.

## Layers

| Layer | What it is | Where |
| --- | --- | --- |
| Rules | Lean's idealised typing rules, as formalised by metalean, with nested inductive blocks | [`metalean/Metalean/{Syntax,Typing}`](metalean/Metalean) |
| Metatheory | Definitional inversion, unique typing, and subject reduction are proved for all of the typing rules. Consistency and relative model soundness are proved through a set model for extensions of a modeled classical base (`propext`, `Quot.sound`, and `Classical.choice` recognized up to definitional equality, plus `Nat ≃ ℕ` transfer) whose inductive blocks satisfy `SetSupported`, covering non-nested blocks and nested blocks at both positive universe levels and `Prop`/level 0 (`NestedSupported₀`). Connecting real environments that contain `sorryAx` through a theorem's dependency closure awaits the Rust refinement and footprint theorem. | [`metalean/Metalean/{Metatheory,Semantics,SetSemantics}`](metalean/Metalean) |
| Lean kernel | A value-based kernel written in Lean against the contract that the metatheory gives, with each check carrying its obligation, and proved sound. It uses the Rust kernel's algorithms (evaluation by values, closures, and reuse of results) without its memory representation, and shows that the contract suffices. | [`metalean/Metalean/Checker/Value`](metalean/Metalean/Checker/Value) |
| Refinement | The Aeneas extraction (translation into Lean) of the Rust kernel at Leap's entry points. Each extracted function of the evaluator and checker gets a postcondition stated in the rules (a successful check constructs a typing of the submitted syntax), operations with a total reference function are proved equal to it, and the call shell is simulated on a journal of its events. | [`refinement/`](refinement) ([end statement](../../lab/ideas/kernel-soundness/kernel-end-statement-leap.md)) |

The Lean kernel is a proof device, not a checker to run: it needs no speed and no input format of its own. It follows the Rust kernel's evaluation strategy, so its contract and its lemmas about values have the shape the postconditions of the Rust functions need. The Rust kernel is not proved to simulate it: the two may choose different reductions, and the Rust kernel's caches have no counterpart in it. Its reader for lean4export files (`Raw.lean`, `RawSound.lean`, `Admission.lean`) served to test the admission rules against real declarations and is not part of the goal.

## Designs

Paper proofs and designs are idea pages in [`lab/ideas/kernel-soundness/`](../../lab/ideas/kernel-soundness):

- [Metatheory of nested inductives](../../lab/ideas/kernel-soundness/nested-inductive-metatheory.md): the extension of metalean's rules and domain model to nested inductive blocks, and what a kernel must establish about a nested declaration.
- [The calculus boundary](../../lab/ideas/kernel-soundness/calculus-boundary.md): which Lean features are rules of the calculus and which the kernel translates away, with the core syntax changes that follow.
- [The kernel contract](../../lab/ideas/kernel-soundness/kernel-contract.md): what each kernel operation must establish for a derivation to exist, the invariant on stored values and caches, the disciplines a kernel must enforce, and which checks they make removable.
- [A set model for nested inductive blocks](../../lab/ideas/kernel-soundness/nested-inductive-consistency.md): consistency for nested blocks, the positivity and universe conditions it needs, and what a kernel's declaration checks establish towards them.
- [Admission of inductive blocks and quotients](../../lab/ideas/kernel-soundness/inductive-admission.md): the specification both kernels implement, step by step on the submitted terms, with the term each rule examines, what it supplies to the soundness argument, the real input that prevents a stricter rule, and what each kernel must change.
- [The end statement](../../lab/ideas/kernel-soundness/kernel-end-statement-leap.md): the theorem to be proved about the Rust kernel at Leap's entry points, `kernel_sound`: which runs count, what a sound transcript is, and the premises it assumes of the build and the library.

## Extraction toolchain and trusted code base

The refinement proof translates the `leap-kernel` Rust crate into Lean 4.36.0 using zkSecurity's forks of Charon and Aeneas. `charon-pp` extracts the crate from `rustc`'s MIR into LLBC (`.llbc`) for Aeneas and for Leap's opaque-source check, and also produces drop-elaborated MIR (`--mir elaborated`) for Leap's guard-drop, staged-drop, and staging-lock checks. `aeneas-pp` translates that LLBC into `Kernel.Types`, `Kernel.Funs`, and external declaration templates, and supplies the `Aeneas.Std` Lean library that the extracted code and proofs build against.

### Forks and pins

- **Rust toolchain (for Charon):** `nightly-2026-09-17` (`rustc 1.100.0-nightly`) with components `rustc-dev`, `llvm-tools`, `rust-src`, and `miri`.
- **Charon:** [zksecurity/charon-pp](https://github.com/zksecurity/charon-pp) at commit `90d3f8dc4cce1bfc0be93af508ead6afee833492` (`charon 0.1.308`, branch `leap-kernel`, merged into `main` at `96017cc4be41cdf2eea9f10b42c38c47f7874353`). It adds 5 commits over upstream `AeneasVerif/charon` `a58d159210b3a36fedeaba4437bda896a8b12f0d` for `&mut`-capturing closures and `--monomorphize-mut` partial monomorphization.
- **Aeneas:** [zksecurity/aeneas-pp](https://github.com/zksecurity/aeneas-pp) at commit `9197b3f6554f9e376013ce15a65cf3917d6ff401` (reachable from `main`, 134 non-merge commits over upstream `AeneasVerif/aeneas` `d1e177bb9fdc17fa62e730d524ac905ba19776ed`), whose `charon-pin` points to `zksecurity/charon-pp` `90d3f8dc4cce1bfc0be93af508ead6afee833492`.

`kernel/verification/refinement/lakefile.toml` and `lake-manifest.json` pin `zksecurity/aeneas-pp` at `9197b3f6554f9e376013ce15a65cf3917d6ff401` (`subDir = "backends/lean"`). `kernel/verification/aeneas/translate.sh` checks the 7-to-40-character revision prefix reported by `aeneas -version` against `lakefile.toml` and by `charon version` against `charon-pin` inside that pinned checkout, refusing to run when either reported prefix does not match. The standalone `backends/lean` Lake files in `aeneas-pp` still name `v4.36.0-rc2`, which Leap's root `v4.36.0` manifest overrides.

### Trusted code base role

**`rustc`, `charon-pp`, `aeneas-pp`, and `Aeneas.Std` are part of the trusted code base.** The Lean soundness theorems prove properties of the extracted Lean definitions (`Kernel.Types`, `Kernel.Funs`) together with the reviewed external models (`TypesExternal.lean`, `FunsExternal.lean`, `models/KernelModel/`) and the `Aeneas.Std` library. Neither Charon nor Aeneas is formally verified. An extraction bug that drops or reorders side effects or mis-translates borrows, arithmetic, or drops, or an unsound `Aeneas.Std` model, could break semantic correspondence between the compiled Rust binary and the proved Lean image.

Five controls narrow this surface without removing the tools from the trusted code base:

- **Opaque call preservation:** `aeneas-pp` removes `simplify_duplicate_calls` from the pass list in `src/pure/PureMicroPasses.ml` (leaving the unreferenced definition in `PureMicroPassesGeneral.ml`), stopping that pass from combining repeated calls. Before every extraction, `extract-refinement.sh` runs `check-two-read-control.sh` against the pinned binaries on two control examples (direct opaque and through a transparent wrapper) to verify that their consecutive identical calls remain distinct monadic binds.
- **Micro-pass audit:** a written review of `aeneas-pp @ 9197b3f6` in `kernel/verification/aeneas/REPRODUCE.md` §5 covers all 62 numbered pass-list entries and post-list stages of `PureMicroPasses.ml` under the `translate.sh` flags (a static audit rather than a check run on extraction).
- **Drop, lock, and opaque-source checks:** `translate.sh` runs a second `charon cargo --mir elaborated` pass and executes `check-guard-drops*`, `check-staged-drops*`, and `check-staging-lock*` on the drop-elaborated MIR, `check-opaque-sources.py` (with its control test) on the first LLBC, and `check-opaque-mapped-control.sh` on the kernel directory.
- **Release codegen parity:** both `charon` passes run with `-Cdebug-assertions=no` and `-Coverflow-checks=no`, matching release builds.
- **Verbatim output and digest verification:** `extract-refinement.sh` copies `Types.lean`, `Funs.lean`, `TypesExternal_Template.lean`, and `FunsExternal_Template.lean` verbatim with no post-extraction rewrites, checks the templates with `check_external_templates.py`, and writes `Generated.stamp` recording the sources digest, `translate.sh` digest, and generated digest (covering `Types.lean`, `Funs.lean`, and `Monotonicity.lean` via `generated-digest.sh`) together with the Charon version, Aeneas revision, and Lean toolchain identifiers. Separately, `kernel/verification/audit/check-image.py` recomputes those digests against the committed kernel sources, `translate.sh`, `selection.txt`, the generated files, `extractedImage`, and the linked ABI `flat.fingerprint`, and `kernel/verification/audit/check-closure-stamp.py` checks `kernel/verification/refinement/inventory/m1-closure.stamp`.

### Reproducing the extraction

Install the pinned nightly toolchain, build `charon-pp` at `90d3f8dc4cce1bfc0be93af508ead6afee833492` and `aeneas-pp` at `9197b3f6554f9e376013ce15a65cf3917d6ff401` (using `opam` and `make setup-charon` rather than `flake.nix`), then run from the repository root with absolute paths to the built binaries:

```bash
cd kernel/verification/refinement
lake env true
cd -
CHARON=/path/to/charon AENEAS=/path/to/aeneas kernel/verification/aeneas/extract-refinement.sh
git diff --exit-code HEAD -- kernel/verification/refinement/generated/Kernel/
python3 -I kernel/verification/audit/check-image.py HEAD
cd kernel/verification/refinement
lake build
```

See [REPRODUCE.md](aeneas/REPRODUCE.md) for the full extraction instructions and micro-pass audit.

## Checking the refinement exports

Run `lake build LeapRefinement Layered ReleaseAudit` from `kernel/verification/refinement`. The `Layered` root imports the [release claims](refinement/audit/ReleaseAudit/Claims.lean). [The library axiom audit](refinement/audit/ReleaseAudit/TransferImports.lean) checks every theorem it imports in `Kernel`, `KernelModel`, `SessionTheory`, `Model`, `ModuleTheory`, `LeapRefinement` and `Layered` against the [library axiom boundary](refinement/audit/ReleaseAudit/Boundary.lean). The audit imports `Layered`, `Model`, `ModuleTheory` and `TransferProofs` together. It reports unlisted dependencies and axioms declared in proof modules as errors, and lists the theorems that transitively depend on `sorryAx`, followed by an informational count of them. Register each public claim with `#audit_export`. Use `#audit_conditional` for the two session compositions from open producer obligations. Their types and fields are checked on each build and appear as `conditional` rows in the manifest.

Each claim prints its elaborated type, named inputs, axiom dependencies and host call sites. `export premise` marks a proposition supplied by the caller and `export input` marks a data argument. Paths such as `export.left` and `export.witness` locate binders inside the conditional conclusion. `constructor` lines identify inputs to particular constructors of a trace or evidence package, including semantic premises such as `FlushBatchAdmit.snocDef.hNatStep`. Which constructor applies depends on the trace. Compare these inputs with the premises in the [end statement](../../lab/ideas/kernel-soundness/kernel-end-statement-leap.md) when describing a release.

The [reviewed manifest](refinement/audit/contracts/expected.tsv) pins the elaborated types, predicate bodies and constructor fields reachable from those claims. The walk follows arguments inside quantifiers, containers and higher-order inputs. The build writes the computed manifest to `.lake/build/release-audit/expected.tsv`. Inspect its diff against the reviewed file before updating an expectation. Run [audit/run.sh](audit/run.sh) to run the prebuild checks, build, `leanchecker` replay, and negative fixtures, and retain the premise and field changes against a previous run. The library boundary includes foreign operations used by conditional results. For production coverage, [inventoryModeled_iff](refinement/audit/ReleaseAudit/Coverage.lean) checks supplied entry lists against the session alphabet (`Call`), and [inventoryModeledM6_iff](refinement/audit/ReleaseAudit/DagCoverage.lean) checks supplied entry lists against the multi-process alphabet (`CallM6`) plus the exempt `snapshot::path` helper. Neither establishes list completeness or executable identity, and neither adds a release premise. To apply a soundness theorem to a release, check the conditions in [what Leap's kernel guarantee covers](../../lab/ideas/kernel-soundness/production-applicability.md) for that theorem, including the source, build settings, and caller and host rules. For the multi-process theorem, also link every successful import or snapshot load to its producer.

The [release consumer inventories](consumer-inventory/README.md) are optional diagnostics that pair elaborator and CLI compiler captures with their executable digests, call sites, and native descriptor tables. The release record identifies the kernel source tree for comparison with the extraction pin.
