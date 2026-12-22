# Benchmarks and tests

The workloads leap is tested and measured against, and the harnesses that build, check and measure them. Workloads are pinned to exact revisions and a toolchain, so results stay comparable. The harnesses expect the pinned workloads and their stock builds laid out as on our VMs; each script's header says what it reads.

## Workloads

- [verif-elab/](verif-elab) ([verif-elab.md](verif-elab.md)): the verification projects CompPoly, CompStark and the Aeneas Lean library, pinned, with their module lists and environment export (`env.sh`).
- [term-elab/](term-elab) ([term-elab.md](term-elab.md)): the stock exports leap reads, made from built `.olean` files with stock Lean: the module exporter (`export`) and the elaboration metadata (`TermElab.lean`).
- [mathlib-slices/](mathlib-slices) ([mathlib-slices.md](mathlib-slices.md)): two fixed Mathlib v4.35.0 benchmarks, `check` (16 files re-elaborated) and `build` (a cold 240-module slice), and a replay of real commits.
- [file-build/](file-build) ([file-build.md](file-build.md)): file builds of every module of the projects from source with leap's own stack, compared with stock; the guard modules (`guards.txt`, `core-guards.txt`), the Mathlib closure check's roots (`mathlib-check.txt`), cold Mathlib (`mathlib-cold/`) and the parser, tactic and pretty-printer dumps.
- [leap-build/](leap-build): `leap build` end to end on small Lake workspaces (`root`, `dep`, `ffi`, `ffi-dep`): the smoke test, cold builds, early cutoff, the plan cache, and the message comparison with stock.
- [leap-build/regressions/](leap-build/regressions): standalone Lean files that pass both stock Lean and `leap lean` with a fresh cache. `validate-part.sh` checks each with both; a stock failure fails the part, a leap failure is a coverage miss by file.
- [lean-tests/](lean-tests) ([README](lean-tests/README.md)): Lean's own test suite run through leap, with the accepted deviations from stock (`deviations.tsv`).
- [lsp/](lsp): the language server's session check on a fixture project (`session.py`) and a differential harness against stock's server (`diff.py`).
- [kernel-arena/](kernel-arena): leap-kernel on the Lean Kernel Arena's Mathlib export (`run.sh`, `export.sh`, pinned by `mathlib.ndjson.sha256`) and A/Bs against main (`ab.sh`, `elab-ab.sh`).

## Measurement

- [memory-milestone/](memory-milestone): the memory milestone, Mathlib as a project's dependency and as the workspace, leap against stock.
- [memory-census/](memory-census): where a build's memory goes (by mapping, page faults, copy-on-write), peak Pss A/Bs against a base tree and stock.
- [heartbeats/](heartbeats): leap's heartbeat counts per command against stock's.
- [breadth/](breadth): the breadth screen, a candidate's speed over the nightly's Lake projects.
- [qualified/](qualified): the measured builds of a qualified speed session (`build.py`), stock's and leap's, of the verification projects and Mathlib.
- `measure-build.sh`, `measured.sh`, `window.py`, `cgroup-anon-peak.py`, `span.py`, `performance.py`, `stock-wall.py`, `cpu-id.sh`: the measured release build, a command's peak memory and wall time in a cgroup of its own, the 8-core span, the regression bounds, stock's wall time, and the processor a measurement ran on.
- `pgo.sh`, `bolt.sh`: the profiles for profile-guided optimisation and BOLT of the measured build.

## Checks and their inputs

- [ci/](ci): the pull request checks' plan (`pr.json`) and job (`job.sh`), run on a fresh VM in the PR's merge with main.
- [gate/](gate): the landing gate's shards (`shard-*.sh`), its verdict (`verdict.py`) and the commands to rerun a failure (`rerun.sh`), the inputs a shard reads (`inputs.txt`), the selected Mathlib shards and Lean tests (`select-contents.py`), and the landing guards (`landing-guards.sh`: silent reverts, generated call stubs, heartbeat sites, shell scripts that do not parse, the unsafe budget). `aarch64-calls.py` checks aarch64 native code for calls LLVM can miscompile, on GitHub's arm64 runners.
- `validate-part.sh`, `validate-builds.sh`: one part of the validation suites on a VM, and its performance builds.
- [lanes/](lanes): the lanes' parts that run on a VM in the checkout: a dependency part (`deps-part.sh`) and the first artifact toolchain set of a format (`leap-seed.sh`) or a refreshed one (`leap-refresh.sh`), the module exports and CompPoly's snapshot regenerated (`export-snapshots.sh`), and the Mathlib closure check's build (`mathlib-check.sh`).
- `ignored-tests.sh`, `restage-check.sh`, `startup-lists.py`, `vm-only.sh`: the elaborator's tests that need built data, the kernel worker's restage check, the learned startup lists, and the guard that keeps whole-machine scripts off a shared host.
- `leapmeta-key.py`, `artifact-format.py`, `export-format.py`, `snap-schema.py`, `cadical.sh`: the keys that name a revision's artifact toolchain set, artifact format, export format and snapshot schema, and the SAT solver a toolchain set ships.
- `project-set.sh`, `leap-toolchain.sh`, `lean-version.sh`, `lean_version.py`, `stock-deps.sh`: a project's dependency set and toolchain set for a tree, its Lean version, and stock's builds of Strata and Veil.
