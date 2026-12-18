# Kernel soundness: trusted base and assumptions

The proof establishes every fact it uses about the kernel's own code, either directly or by proving a runtime check sound. This page catalogs what remains trusted outside the proof and the conditions required to apply the soundness theorems.

Paths below abbreviate `S/` for `kernel/verification/refinement/src/LeapRefinement/Statement/`, `M/` for `kernel/verification/metalean/Metalean/`, and `L/` for `kernel/verification/refinement/layered/Layered/`.

## Overview

For any fact about the kernel's own code, the proof must be applied at the call site. A name appearing in the premise inventory alone does not show that callers use it.

| Area | What is assumed | Key references |
| --- | --- | --- |
| **Toolchain and extraction** | Deployed binary matches `extractedImage` (`StdLibAndImagePremises.kernelImage`, `b.kernel = extractedImage`), `rustc` compiles faithfully, Charon/Aeneas extract faithfully, and Lean checks the proof | `S/BuildPremises.lean` |
| **Logical axioms** | Lean's three axioms (`propext`, `Classical.choice`, `Quot.sound`), plus `Cardinal.exists_inaccessibles` for the set model and consistency | `M/SetTheory/Cardinal/Inaccessible.lean` |
| **Rust `std` and crates** | General specifications for opaque `std` operations and five pinned crates in `Cargo.lock` | `S/BuildPremises.lean`, `models/KernelModel/` |
| **Host and caller rules** | Well-behaved OS memory/threads/files, handle borrowing, call-return pairing, and retirement after unwind | `Host/WellBehaved.lean`, `S/Host.lean`, `S/MultiProcessHost.lean` |
| **Cryptographic hash** | Multi-process theorem leaves a BLAKE3 collision as an explicit alternative rather than assuming collision resistance | `L/MultiProcessTheorem.lean` |
| **Snapshot files and mappings** | Unmodified staging files between exclusive creation and rename, plus byte-stable mapped backings | `kernel/src/snapshot.rs`, `S/MultiProcessHost.lean` |

## Rust standard library externals

`StdLibAndImagePremises` extends `StdLibraryLaws` (`S/BuildPremises.lean`) for operations left opaque by extraction:

- **Core types and collections:** Laws for `NonZeroUsize`, `HashMap`, `HashSet`, `mem::take`, `Result::is_err`, `Option`/`str` equality, four `Vec` operations, `core::mem::size_of` (`sizeOfTotal : ∀ T, ∃ n, core.mem.size_of T = ok n` and `sizeOfUsize : core.mem.size_of Usize = ok 8#usize`), and the 64-bit platform premise (`platform64 : System.Platform.numBits = 64`).
- **Sorting (`sortUnstableByKeyLaw`, `sortUnstableByLaw`):** `sort_unstable_by_key` requires a pure, total key function and a lawful `Ord` defining a total preorder on the keys. `sort_unstable_by` requires a pure, total comparator defining a total preorder. Under those conditions, a successful sort returns elements in non-descending order preserving multiplicities (relative order of equal elements is not assumed).
- **Zero-assumption proof devices:** `core::mem::size_of_val` and `String::capacity` are banned from generated cores (`refuse_in_cores`), and `Arc::get_mut` is proved as a theorem (`arcGetMutLaw` in `L/Check/ArcLaw.lean`).
- **`Chars::next`:** Defined directly in pinned `Aeneas.Std` (`core.str.iter.IteratorChars.next`, with no local patches) as UTF-8 decoding via `String.fromUTF8?`. Its behavior on `string_list` is proved in `L/Nbe/Physical/StringsNats.lean` (`chars_next_cons`, `chars_next_nil`, `string_list_step`, `string_list_stepP`).
- **Concurrency primitives:** Worker and settlement proofs use `std` thread, unwind, and mutex primitives, while the checkpoint proof uses linearizable `AtomicU64::fetch_update` with `checked_add(1)` to derive positive, distinct owners within a run and strictly increasing owners for successive calls on the same input (`src/LeapRefinement/Host/RunDraws.lean`).

## Third-party crate models

Five crates pinned in `kernel/Cargo.lock` carry general models not shaped to Leap:

| Crate | Version | Modeled specification | Model location |
| --- | --- | --- | --- |
| `num-bigint` | `0.4.8` | `BigUint` as natural numbers with exact arithmetic, bitwise ops, comparison, and conversions | `models/KernelModel/BigUint.lean` |
| `smallvec` | `1.16.4` | `SmallVec` as a vector, with inline storage and capacity unobservable | `models/KernelModel/Collections.lean` |
| `rustc-hash` | `2.1.3` | `FxHasher` write transcript and 64-bit widening 128-bit multiply compression (all 64-bit targets except `sparc64` and `wasm64`) | `models/KernelModel/FxHash.lean` |
| `bytemuck` | `1.25.2` | Little-endian `cast_slice` between bytes and 32/64-bit words, failing when length does not divide | `models/KernelModel/FlatCast.lean` |
| `num-traits` | `0.2.19` | Default `ToPrimitive::to_u32` through `to_u64` (unreached by any theorem root) | `generated/Kernel/FunsExternal.lean` |

`bytemuck::cast_slice` also panics on misaligned slices, which the model does not state. Alignment is enforced by the loader (`Image::load` calls `Image::from_mapped` in `flat.rs`, rejecting backings not 8-byte aligned) as part of the mapped-backing contract. Other third-party crates carry no model: `memchr` and `mimalloc` are uninterpreted, and `blake3` is treated as a pure function (`blake3::hash`).

## Host, caller, and multi-process rules

For a single session, `Runs` (`S/{Host,Runs}.lean`) requires a host obeying reference rules for memory, threads, unwinding, synchronization, limits, files, reference counts, and public calls (`WellBehavedHost H`). Callers must obey handle borrowing and drop rules, keep at most one open public call per lane, pair every normal or unwinding exit with its call on the same lane, and never pass a retired input after an unwind (`Run.WellBehavedCaller`).

For multi-process builds, `MultiProcess.Runs` records each process's replay under `MultiProcess.ConcurrentRuntime` (`S/MultiProcessHost.lean`), enforcing `MultiProcess.CallerBorrowing`, `MultiProcess.CallReturnPairing`, and `MultiProcess.NoReuseAfterUnwind`. If a call unwinds, its input is retired from all future calls. If `bindCheckers` unwinds, the moved pool handle stays consumed, while an unwinding `cloneCheckers` leaves the shared pool handle usable.

## Metatheory axioms and cryptographic hash

- **Logical axioms:** The typing and well-formedness proofs use only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). The set-theoretic model and consistency proofs additionally assume `Cardinal.exists_inaccessibles`, a strictly increasing infinite sequence of inaccessible cardinals.
- **BLAKE3 (`blake3` 1.8.7):** Treated purely as a deterministic function (`section_hash` in `artifact/io.rs`). The multi-process theorems (`L/MultiProcessTheorem.lean`) do not assume collision resistance. Instead, their conclusion offers an explicit disjunction: either two distinct committed module sections in the family share a BLAKE3 digest, or soundness and consistency hold for every process.

## Snapshot files and mapped backings

Two operating-system assumptions apply specifically to snapshot calls:

1. **Unmodified staging files:** `Staged::create` opens a new staging file with `create_new` (`kernel/src/snapshot.rs`), `Writer::new` (`flat/writer.rs`) verifies it starts empty at offset 0, and `Staged::rename` publishes it atomically without ever modifying a published file in place. The proof assumes no other program writes to the staging file or rebinds its path between creation and rename (the `envFile`-only condition `MultiProcess.ExternalStagingUnmodified` / `MultiProcess.EnvFilePreservesStaging` along one realized `BoundaryReplay`, applied only to writes a load relies on via `MultiProcess.UsedSnapshotWrite W k` in `S/MultiProcessAPI.lean`). Noninterference by other activations of the same kernel process is not assumed.
2. **Byte-stable mappings:** A mapped backing's bytes remain unchanged for the entire lifetime of the input (`Backing` in `kernel/src/snapshot.rs`), and each successful load reads bytes matching an earlier successful write in the family (`ArtifactProvenance.snapshotMatch` in `S/MultiProcessAPI.lean`).
