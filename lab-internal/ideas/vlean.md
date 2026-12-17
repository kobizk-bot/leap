# Weaving `vlean` into `leap`

## Goals

1 (fast checking without trusting a cache server), 2 (zero-knowledge proofs of closed-source Lean code), 4 (verified package caches and closed-source interfaces).

## Sketch

[vlean](https://github.com/zksecurity/vlean) proves Lean 4 kernel checking directly in custom OpenVM SWIRL/Plonky3 AIRs (no zkVM). An untrusted tracer records only the successful typing derivation; the kernel circuit `K` checks those inference rules over LogUp buses, and recursive `Link` / `Join` circuits fold batches into a composable Merkle accumulator (`P → Q`) keyed by Poseidon2 content addresses (`core = H(address, info_digest, axiom_set_digest)`).

Two architectural choices make `vlean` fit `leap` directly:

- Both `leap-kernel` and `vlean` treat theorems as opaque and exclude `unsafe`/`partial` declarations from the safe logic.
- In `vlean`, a theorem's address commits only to `(name, statement)`—proofs are checked in-circuit and never hashed, while their transitive axioms go into `axiom_set`. A definition's address and interface commit to `value_digest`, and `K` opens a definition's value only when an importing batch unfolds it.

This enables two complementary integrations with `leap`.

### 1. Trustless dependency checking (cryptographically attested bases)

Today, `leap build` downloads prebuilt dependency caches (such as Mathlib) over HTTPS checked only by SHA-256 (`elab/src/build/dependency_cache.rs`), and `leap-kernel` replays imported kernel sections linearly without re-type-checking them ([module artifacts](../../lab/ideas/module-artifacts.md)). Removing trust in the cache server currently requires rebuilding dependencies or re-checking all of Mathlib in `leap-kernel` (~76 s wall time and ~6.2 GiB RSS at 4 threads, vs ~41 CPU-minutes in stock Lean).

With `vlean`, a release server or CI prover publishes a single ~300–600 KB `vlean` proof `E → R_deps` alongside a dependency set's artifacts. A downstream user checking a project (or running `comparator` / `leap check --verify-deps`) never trusts the server and never re-checks Mathlib:

1. **Verify one `Join` STARK (`E → R_deps`)** against locally cached verifying keys.
2. **Lazy, interface-only boundary authentication in `leap-kernel`:** Load dependency kernel sections in an unauthenticated state. Whenever `leap-kernel` checks a downstream safe declaration and touches an imported constant (and transitively anything referenced by its *interface*: type, unfolded definition body, or recursor rules—never theorem bodies), compute its `vlean` `(address, info)` directly from `leap-kernel`'s binary representation, verify its Merkle opening to `R_deps`, and propagate its `axiom_set`.
3. **Check only the project's own declarations** natively in `leap-kernel`.

Why this saves work over re-checking (and beats `dean` on trust):

- **Proof terms vanish:** In Mathlib, ~71% of declarations (~525k of ~739k) and ~87% of expression mass are theorems. Skipping theorem proofs shrinks all of Mathlib to ~28.7M distinct interface digests—and a typical downstream project only touches a small cone of that.
- **No `lean4export` NDJSON:** Hashing directly over `leap`'s binary kernel sections eliminates the JSON serialization/import bottleneck that dominates `dean`'s verifier runs.
- **Incremental composition:** Extending a proven Mathlib root `E → M` with a new package `M → node(M, Lib)` or a version delta `M → node(M, Δ)` costs one `Join` (~16 s), never re-proving `M`.
- **Clean soundness boundary:** `vlean` does not enforce cross-batch name freshness in its Merkle tree, relying on a "common interpretation" of each address. Because `leap-kernel` enforces one declaration per name in its environment and `vlean` addresses hash referenced addresses, authenticating each installed dependency against `R_deps` discharges that premise automatically.

Where it does **not** save work:

- **Not in the local edit loop:** Kernel checking is only 5–20% of building from source ([kernel share](../../lab/bench/kernel-share.md)), and `vlean` proving is orders of magnitude slower than `leap-kernel` (hours for `Init` vs seconds natively). Proving runs offline on CI/prover machines; local `leap` builds only verify.
- **No cross-name citation out of the box:** Because `vlean` hashes declaration names into addresses, it directly gives attested bases and same-name incremental reuse, not `dean`-style cross-name citation (`MyMod.foo` citing `Donor.bar`).
- **Elaboration data stays untrusted:** `vlean` certifies only the `kernel` section of an artifact, not `data`/`entries`/`parser` (simp sets, instances, notations, IR, `unsafe`/`partial` code). That preserves logical soundness—the elaborator is already untrusted—but does not sandbox untrusted meta/IR code.

### 2. Closed-source interfaces (`hidden def` / `hidden theorem`)

`leap` can expose surface syntax for cryptographically backed opaque interfaces:

```lean
hidden def myClosedSourceFunction : Nat → Nat

hidden theorem myClosedSourceFunction_correct : IsCorrect myClosedSourceFunction
```

On the prover's machine, the author writes ordinary Lean `def` and `theorem` declarations (so proofs can unfold `myClosedSourceFunction` and use arbitrary private helpers) and runs `vlean` (or a `leap seal <Module>` command that extracts non-`@[expose]` `public` declarations from a Lean `module` into a `hidden` interface plus proof).

On the consumer's machine:

- **Elaborator:** Treats `hidden def` as `opaque` (callable, never unfoldable) and `hidden theorem` as a proof-absent theorem.
- **`leap-kernel`:** Never treats `hidden` declarations as blind axioms. Admission requires a valid ZK-wrapped `vlean` proof showing:
  1. Each `hidden def` was admitted with tag `definition` (not `axiom`), exact name and type, and axioms inside the consumer's allowlist (no `sorryAx`).
  2. Each `hidden theorem` was admitted with tag `theorem`, exact name and type **referencing the exact `address` of each `hidden def` it mentions**, and allowed axioms.
- **Composition:** Downstream public Lean code imports `myClosedSourceFunction` and proves further theorems using `myClosedSourceFunction_correct`—all referring to the same pinned function, with all private helpers hidden inside the proof. Because `vlean`'s `K` circuit imports definitions without opening `value_digest` unless unfolded, downstream modules can even be `vlean`-proved on top of the hidden interface.

Two properties are required to make `hidden` genuinely private and meaningful:

- **Outer ZK wrapper:** `vlean`'s OpenVM SWIRL/WHIR backend currently has **no zero-knowledge hiding**. Rather than adding ZK across all 238 AIRs of `K`, wrap only the final 45-AIR `J` proof in one outer ZK circuit (e.g. Groth16 / Plonk / ZK-STARK) that keeps `K`/`L`/`J`, the Merkle root `R`, Merkle paths, and each `hidden def`'s `value_digest` private—preventing both STARK trace leakage and dictionary attacks against low-entropy secret bodies.
- **External anchoring:** Without further constraint, `hidden def f` + `hidden theorem : IsCorrect f` only proves existence of *some* `f` satisfying `IsCorrect`. For real closed-source software, `IsCorrect` should bind `f` to an observable artifact (e.g. the hash of a compiled binary, circuit, or model weights via verified semantics).

## Blockers and open items

### On the `vlean` side

- **Complete `Init` → Mathlib proving coverage:** Full-`Init` runs still exclude a tail of oversized units (~3.5k of ~58.5k at current row/RAM caps), and Mathlib (~739k declarations, ~12–18× `Init`) has not yet been proved end-to-end. Needs finished judgment-cut coverage and parallel/GPU proving capacity for Mathlib.
- **Cached/serialized verifier keys:** `vlean-verify` currently regenerates the `K`, `L`, `J0`, and `J` keys from scratch on every run, which makes naive strict verification of `Init` slower than re-checking `Init` in `leap-kernel` (~64 s vs ~4.3 s). Verifying keys must be serialized/cached against hardcoded pins so STARK verification is sub-second.
- **Lean toolchain pin alignment:** `vlean`'s `K` circuit pins Lean 4.36.0 primitive addresses (`Nat`, `String`, `Eq`), while `leap` targets 4.35.0. Either add a 4.35.0 `K` key in `vlean` or align when `leap` moves to 4.36.0.
- **Outer ZK wrapper (for `hidden`):** Build a single outer ZK circuit verifying the final `J` proof plus private `hidden def` / `hidden theorem` Merkle openings (hiding `R` and unsalted `value_digest`s).

### On the `leap` side

- **Binary `vlean-hash` adapter:** Hash declarations directly from `leap-kernel`'s binary kernel sections with SIMD-packed Poseidon2 (no `lean4export` NDJSON).
- **Authenticated-import mode and axiom tracking in `leap-kernel`:** Support loading dependency sections unauthenticated, verifying `vlean` Merkle openings lazily on first read of each touched interface, and propagating opened `axiom_set`s through downstream declarations.
- **Cache distribution format:** Attach `.vlean` proof + Merkle layout sidecars beside dependency cache archives (`KEY.tar.zst`) in `dependency_cache.rs`.
- **Surface syntax and sealing workflow:** Design `hidden def` / `hidden theorem` (and how it relates to Lean 4's `module` / non-`@[expose]` visibility and `leap seal`), plus proof-file binding in project/package metadata.
- **Prover-side synergy (longer-term):** Feed `vlean`'s recorder directly from `leap`'s binary artifacts (or explore a faster NbE-backed recorder) to shrink the ~35% of `vlean` wall time currently spent in planning and recording.

### Cheapest first experiments

| Question | Cheapest experiment |
| --- | --- |
| Does lazy `vlean` boundary checking actually beat `leap-kernel` in wall time and RAM? | Cache `vlean`'s `J0`/`J` VKs, take an existing `Init` publication (`E → R_Init`), and prototype lazy binary Poseidon2 hashing + Merkle opening in `leap-kernel` for a small `Std`/project slice over `Init`; compare wall time and RSS against `leap-kernel`'s 4.3 s full `Init` check. |
| How fast is full-Mathlib interface hashing directly from binary artifacts? | Run SIMD-packed Poseidon2 over `leap`'s binary Mathlib kernel sections (~28.7M distinct interface digests, skipping theorem bodies) and compare against `leap-kernel`'s 75.6 s full check. |
| What does the outer ZK wrap over `J` cost? | Benchmark wrapping one 45-AIR `vlean` `J` proof + two Merkle openings (`hidden def` + `hidden theorem`) in OpenVM's outer ZK wrapper or a standalone ZK circuit. |

## Builds on

[zk proofs of kernel checking](../../lab/ideas/zk-kernel.md), [native module artifacts](../../lab/ideas/module-artifacts.md), [content-addressed declaration store](../../lab/ideas/content-addressed-store.md), [`leap build`](../../lab/ideas/leap-build.md), [dean](../refs/dean.md), [look up checked work in dean](dean-lookup.md), [leap-kernel](../../kernel/README.md).
