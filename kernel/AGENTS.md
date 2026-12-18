# Agents

`leap-kernel` is a safe-Rust Lean 4 kernel checker under `kernel/src/` (`unsafe_code = "forbid"` in [Cargo.toml](Cargo.toml)). Its Lean 4.36 soundness and consistency proof lives under `kernel/verification/`:

- `metalean/` holds the idealized formalization of Lean's typing rules, its metatheory and set-theoretic consistency model, and a value-based specification kernel.
- `refinement/` holds the Aeneas extraction (translating the Rust kernel into Lean) and the end-to-end refinement proofs.

See [README.md](README.md), [verification/README.md](verification/README.md), and [verification/ASSUMPTIONS.md](verification/ASSUMPTIONS.md) for the architecture and trust assumptions.

## Soundness boundary

Every change under `kernel/src/` must stay compatible with the soundness argument in [kernel-contract.md](../lab/ideas/kernel-soundness/kernel-contract.md), [calculus-boundary.md](../lab/ideas/kernel-soundness/calculus-boundary.md), [nested-inductive-metatheory.md](../lab/ideas/kernel-soundness/nested-inductive-metatheory.md), and [nested-inductive-consistency.md](../lab/ideas/kernel-soundness/nested-inductive-consistency.md), or update the proof alongside it.

Shortcuts that reuse results across scopes, prune captured environments, or publish equality results speculatively violate the invariant. Keep `unsafe_code = "forbid"` in [Cargo.toml](Cargo.toml).

## Proof rules (`kernel/verification/`)

- Develop `kernel/verification/metalean/` in place and keep its `LICENSE` and `README.md`.
- Fix Lean warnings at the source immediately, including style and unused-binder warnings. Never suppress diagnostics or disable linters to pass a build.
- Develop proofs at `20,000` heartbeats (set via `maxHeartbeats = 20000` in both `lakefile.toml` files). Fix slow proofs instead of raising the limit. Only an individual proof that would require major reengineering at `20,000` may use Lean's default `200,000`. Never exceed `200,000` or disable the limit.
- Do not introduce `sorry`, `native_decide`, or unreviewed axioms. Do not weaken theorem statements or add `Prop`-valued hypothesis structures to pass obligations between proof layers.
- The Lean value kernel in `metalean/` is a specification device, not a production checker. Do not do speed work or export-format work on it.
- Keep documentation evergreen: describe what the system is and how to run it, with no status logs, certificates, or commit histories.

## Build, test, and audit

**Rust crate** (from `kernel/`):

- `cargo test --release` runs the unit and integration tests.
- `./build.sh` builds a profile-guided (PGO) release binary.
- `python3 tests/regress.py` runs the in-repo regression fixtures. External corpora are opt-in via `ARENA`, `CONLECHE`, `CATALOG_WITNESSES`, and `OFFICIAL_FINDINGS`.
- `python3 tests/threads.py` checks that single-threaded and multi-threaded runs produce the same verdicts and output.

**Lean proof** (from `kernel/verification/refinement/`):

- `lake build` (or `leap build`) builds all default targets, including `ReleaseAudit`.
- `lake env lean -DmaxHeartbeats=20000 scripts/end_walk.lean` walks the single-session roots (`Layered.Stateful.kernel_sound_assembled`, `Leap.Statement.kernel_consistent`) and multi-process roots (`Leap.Statement.MultiProcess.kernel_sound`, `Leap.Statement.MultiProcess.kernel_consistent`) for axiom and `sorry` dependencies.

**Full audit** (from `kernel/verification/refinement/`):

- `bash ../audit/run.sh OUT ""` runs the prebuild checks (`check-imports.py`, `check-image.py`, `check-statement-files.py`, `check-closure-stamp.py`, and their controls), `lake build`, negative fixtures, and `leanchecker --fresh` replay of all default targets and `Metalean`.
