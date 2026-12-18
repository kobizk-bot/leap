# When does the kernel soundness argument apply to Leap?

`leap-kernel` has a machine-checked Lean 4.36.0 proof of soundness and consistency for its typed checking engine (`Leap.Statement.kernel_sound`, `Leap.Statement.kernel_consistent`, and their `MultiProcess` companions), with zero admitted proof steps (`sorryAx`) anywhere in the proof library.

Every safe declaration the engine accepts is derivable in metalean's typing rules. Assuming a strictly increasing infinite sequence of inaccessible cardinals (Metalean's inaccessible-cardinal axiom), if every accepted safe axiom is one of Lean's three standard axioms, `Leap.Statement.kernel_consistent` exports a set-theoretic model (`HasSetModel`) in which every derivable closed typing and equality judgment holds and every proposition proved in that environment is true, and shows the accepted environment is consistent and cannot prove `False`.

**This page makes no claim that a released Leap executable is verified.** The proof covers the Rust source as translated by Charon and Aeneas under the trusted base and host, caller, and artifact-provenance rules below (translation and `rustc` compilation are trusted, not proved).

As a deliberate prioritization, the standalone `lean4export` NDJSON reader and export checking path sit outside the proof because we verified the typed kernel interface used by the Leap toolchain first (whereas `con-leche`, `con-ron`, `con-agua`, and `con-panqueque` verify their `lean4export` parser over the input bytes, with file reading and worker scheduling assumed or left to a small trusted driver or harness).

Leap's elaborator, error recovery, unsafe and partial definitions, completeness, performance, termination, and release-binary matching also sit outside scope.

Applying the proof requires answering two independent questions:

1. Does the formal proof establish the result for every execution allowed by its model?
2. Does the program we ship actually run within that model?

## What a successful check means

The [single-session theorems](refinement/layered/Layered/Theorem.lean) model a history of calls and answers on kernel states (called *inputs* in the code). At each point in that history, the theorems and their proofs establish:

- **Soundness:** a well-formed metalean environment for all safe declarations whose checks have settled (passed checking and not been rolled back), justifying successful inspections and positive query answers under their stated conditions. A negative answer or refusal does not prove equality or typing is impossible.
- **Set-theoretic model:** Assuming a strictly increasing infinite sequence of inaccessible cardinals (Metalean's inaccessible-cardinal axiom), if every accepted safe axiom on an input is one of `propext`, `Classical.choice`, and `Quot.sound` at their standard types, `Leap.Statement.kernel_consistent` exports a set-theoretic model (`HasSetModel`) of the realized environment in which every derivable closed typing and equality judgment holds (and every proposition proved in that environment is true). For open judgments, `Metalean.soundness` proves the same under every valuation satisfying the context, and `kernel_sound`'s consistency proof constructs such a model for each dependency-closed subset using only those axioms.
- **Consistency:** Under those same conditions, `Leap.Statement.kernel_consistent` shows the realized environment is consistent (no closed term of type `∀ P : Prop, P`). Even when other declarations use `sorryAx`, `kernel_sound` gives the same consistency guarantee for any dependency-closed subset (including required built-ins) using only those axioms.

### Error recovery and replacement axioms

A build may continue after the kernel rejects a proof. [Recovery](../../leap/src/kernel/worker.rs) can discard the rejected body and install a named axiom instead, which downstream theorems may then depend on. Suppressing a refusal diagnostic still fails a source build and prevents Leap from publishing an artifact, but Lean code can let a module build by catching a refusal exception or clearing the logged error (as `#guard_msgs` does when expecting an error).

If recovery keeps a refused declaration in the environment, it is exported as a replacement axiom. A successful build alone therefore cannot show that every proof was accepted: inspect a theorem's dependencies with `#print axioms` in the environment you intend to use.

For example, in [caught_kernel_refusal_use.lean](../../leap/tests/fixtures/caught_kernel_refusal_use.lean), `kernelProbeBad` depends on an axiom of its own name, while `flippedRetried` has no axiom dependencies. See [production applicability](../../lab/ideas/kernel-soundness/production-applicability.md#6-what-each-result-means) for build-reporting paths and the [changelog](../../CHANGELOG.md) for recovery-budget differences from stock Lean.

### Multi-process builds

The [multi-process theorems](refinement/layered/Layered/MultiProcessTheorem.lean) (`Leap.Statement.MultiProcess.kernel_sound` and `Leap.Statement.MultiProcess.kernel_consistent`) link imported module sections and loaded snapshots back to the processes that produced them, requiring a consistent provenance graph across the family of runs.

Its conclusion includes one explicit alternative to soundness: two distinct module sections written by successful commits anywhere in the family sharing the same BLAKE3 digest. Applying the soundness conclusion requires ruling out such a collision across all committed sections in the family, including sections nobody imports.

When imported data was built on another machine, those provenance requirements extend off the local host. Two cases apply to Leap builds: prebuilt dependency caches (fetched by `leap cache get`, fetched automatically by `leap build` when the dependency set is not complete locally unless `--no-cache` or `--offline` is passed, or reused from earlier downloads in `~/.cache/leap`) and the toolchain libraries and kernel images bundled in a Leap release. A cache archive holds dependency modules' artifacts with their kernel sections and can include the set's dependency snapshot, kernel image, and startup caches. A direct import of a cached kernel section or a load of a cached or bundled image skips local re-checking. Local kernel checks run on the new declarations of modules built from source, converted from stock `.olean` files, or repacked from a cached module for a different set of imports on the local machine (a declaration an import already has can be adopted from that import).

For dependency caches, Leap checks the downloaded archive against a SHA-256 digest from the same server (default `https://leap.mitscha-baude.at/cache/<Lean version>`, overridden by `LEAP_CACHE_URL`) and checks each artifact against its own content hash, taking a module's entry only under the module's own key. Those hash checks do not establish provenance along a matching-build run graph (for a download those builds ran elsewhere and the packager may itself have reused artifacts), so using the cache trusts the cache host to supply genuine, unmodified output of matching kernel runs. Because Leap binaries come from GitHub releases of `zksecurity/leap`, the cache host is a trusted party beyond the release, whereas bundled toolchain libraries and kernel images sit inside the release's own trust boundary (see [shipped libraries and downloads](../../lab/ideas/kernel-soundness/production-applicability.md#shipped-libraries-and-downloads)).

## What to trust and what to check

| Condition | Inspectable evidence | Limit of that evidence |
| --- | --- | --- |
| The executable contains the kernel modeled in Lean | [Extraction recipe](aeneas/REPRODUCE.md), [Generated.stamp](refinement/generated/Kernel/Generated.stamp), [check-image.py](audit/check-image.py), release binary digests | Matching source does not verify `rustc`, Charon, or Aeneas. A digest identifies a file without proving its behavior. |
| Logical foundations and modeled libraries match their specs | [Base assumptions](../../lab/ideas/kernel-soundness/stateful-layer-premises.md) (Lean axioms, inaccessible cardinals, Rust library laws) and [host rules](refinement/src/LeapRefinement/Host/WellBehaved.lean) | These are assumptions about the proof system, OS, and external libraries, not proved properties of them. |
| Clients respect handle ownership and borrowing | [Caller rules](refinement/src/LeapRefinement/Statement/Host.lean), [worker.rs](../../leap/src/kernel/worker.rs), and [checker dispatch tests](../src/parse/checkers.rs) | Every call path must pair exits, honor borrows, and retire unwound inputs. Shared pointer counts alone do not prove reader lifetimes. |
| Imported data comes from its producer and stays intact | [snapshot.rs](../src/snapshot.rs), [checkpoint.rs](../../leap/src/build/checkpoint.rs), and [multi-process host rules](refinement/src/LeapRefinement/Statement/MultiProcessHost.lean) | A rename does not rule out interference with a staging file, mapped bytes must stay stable, and read permission or hash checks do not prove provenance (including for downloaded dependency caches and bundled release images). |
| All paths reaching the kernel are accounted for | [Consumer inventories](consumer-inventory/README.md), [native ABI](../../leap/lean-rt/src/native/abi.rs), [foreign calls](../../leap/lean-rt/src/capi.rs), and worker startup | Direct call lists miss callbacks, loaded native code, and IPC, and a possible target is not necessarily the actual target. Every command, worker, and subprocess needs its own assessment. |

## How to check a particular build

From a Git checkout containing the stamped source revision:

```sh
python3 -I kernel/verification/audit/check-image.py HEAD
```

This verifies the source tree, extraction recipe, generated files, and kernel interface fingerprint against the proof statement.

To check the proof itself, follow the [build and audit instructions](README.md#checking-the-proof-and-audit) and run the axiom walk from `kernel/verification/refinement/` to confirm neither theorem depends on `sorryAx` (Lean can build a theorem that depends on an admitted step):

```sh
lake env lean -DmaxHeartbeats=20000 scripts/end_walk.lean
```

For a distributed executable, start from the release record under `consumer-inventory/releases/<tag>/` once published (`release.json` for source, compiler, and executable digests; `cli.json` and `elaborator-worker.json` for compiled operations) and follow the [inventory verification steps](consumer-inventory/README.md).

A release assessment should pin the exact distribution, inventory, and proof revisions, link each process's entry points, callbacks, lifetimes, and error paths, and mark unresolved paths explicitly. If a matching record or argument is missing, coverage remains unestablished, and auditing the kernel worker alone leaves the client and other processes open.

See the [elaborator caller guide](../../leap/KERNEL-CALLERS.md) for concrete change scenarios and [production applicability](../../lab/ideas/kernel-soundness/production-applicability.md) for the call-boundary and release-coverage conditions.
