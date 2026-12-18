# Fast first build from the leap cache

A fresh project that imports Mathlib builds from the leap cache with `leap cache get` then `leap build`. This note is about making that first build much faster than stock's `lake exe cache get` then `lake build`, with lower peak memory.

## Where the time and the bytes go

Measured on an Intel Core Ultra 5 235 (14 cores) with leap 4.36-0.9 and Mathlib fc4f59e577fe, with a fresh home, using the `run-cache.sh` harness (medians of two ABBA rounds) and profiling runs.

| | Stock | Leap |
| --- | ---: | ---: |
| First build, wall | 27.5 s | 65.3 s |
| Peak anonymous memory | 0.53 GiB | 1.22 GiB |
| Peak PSS | 7.21 GiB | 2.97 GiB |
| Bytes downloaded | 461 MB (9117 `.ltar`, 6.8 GB unpacked) | 891 MB (one archive, 6.11 GB unpacked) |

Leap's 65 s:

- `leap cache get`, 32–34 s: one curl download of the 891 MB mathlib archive into a file (27.8 s at 32 MB/s), then its SHA-256, a single-threaded zstd decode and untar, and artifact verification, in sequence.
- `leap build`, 29–30 s, mostly serial (24 s user, 12 s system CPU):
  - building native libraries: 4.7 s
  - workspace plan: 2 s
  - the kernel image: 22.8 s, replaying 9117 modules into the kernel and writing a 1.36 GB image plus a 240 MB dependency snapshot
  - the project itself: under 0.5 s

The link is the bound for the download: the archive comes at 32 MB/s whether over one HTTP stream or 4, 8 or 16 range requests. Without fewer bytes, the download alone takes about as long as stock's whole first build.

The archive by artifact section:

| Section | Raw | zstd-3 | Share of compressed | Read by the first build | Read by a later build |
| --- | ---: | ---: | ---: | ---: | ---: |
| Constants | 2.71 GB | 576 MB | 49% | 1.45 GB | 0.18 GB |
| ColdEntries | 0.93 GB | 229 MB | 20% | 0.36 GB | 0.04 GB |
| Kernel | 0.79 GB | 189 MB | 16% | all | none |
| Entries | 0.42 GB | 90 MB | 8% | 0.32 GB | 0.21 GB |
| Ir | 0.28 GB | 59 MB | 5% | 0.27 GB | 0.11 GB |
| Module, Records | 0.11 GB | 22 MB | 2% | all | little |
| Headers | 0.88 GB | 8 MB | 1% | | |

"Read" is the artifacts' resident page-cache bytes after evicting them and building. It is page-granular with readahead, so it overcounts. The first build reads most of everything because it makes the kernel image and the dependency snapshot. A later build, which has them, reads well under a tenth of the archive. The zstd window does not matter: 2^27 and 2^29 compress the archive's tar to the same size.

What the first build derives:

| Derived | Raw | zstd-19 | Cost to make |
| --- | ---: | ---: | ---: |
| Kernel image | 1.36 GB | 465 MB | about 20 s of replay |
| Dependency snapshot | 240 MB | 27 MB | a few seconds |

## Plan

A review panel of two reviewers (Claude Fable and Gemini Neon) researched the code independently and agreed on this plan, with input from the kernel reviewers and the artifacts worker. Claims are marked **code** (file:line at commit e584e89cd7), **measured**, or **estimate**. Compressed sizes per section are the zstd-3 shares above scaled by 0.76 to the 891 MB archive, so they are estimates. The findings below correct some of the measurements above.

### Summary

| Step | Wire | Wall (estimate) | Peak anon (estimate) |
| --- | ---: | ---: | ---: |
| Stock, measured | 461 MB | 27.5 s | 0.53 GiB |
| Leap today, measured | 891 MB | 65.3 s | 1.22 GiB |
| 1. Streaming get, native libraries during the download | 891 MB | 55.5 s | 1.22 GiB |
| 2. Ship the snapshot, the startup caches and the kernel image | 1406 MB | 48 s | 0.65–0.75 GiB |
| 3. In-process build for a chain of modules | 1406 MB | 47 s | below stock, to be confirmed |
| 4. Slim image on the wire | 1131–1156 MB | 39–40 s | same |
| 5. Base tier and deferred tier | 510–535 MB | 19–21 s | same |
| 6. Gated: hot set and clustered fetch for Constants | 415–460 MB | 16–18 s | same |
| K. Kernel train: registry trim | −60 to −90 MB | −2 to −3 s | same |

- Steps 1 to 5 are the main target: about 1.3 to 1.45 times faster than stock, with less memory if step 3 measures as estimated.
- With step 6 and K it is about 1.7 to 2 times. We see no route to more on a 32 MB/s link: the kernel offers no environment that loads on demand.
- The wall figures are the scored 65.3 s minus each step's saving. Summing the profile run's parts gives about 2 s less at every row (18.5–19.5 s at step 5): the profile's get and build add to 63.2 s against the scored 65.3 s, and step 0 has to find that gap.
- Step 2 raises the wire bytes and still wins: the 23 s of local work it removes costs 16 s of link. Steps 2 and 4 can be published together if an intermediate release is not wanted.

### Findings

- **The kernel environment already has no imported proofs**. A theorem enters the kernel as `Kind::Opaque` with a 16-byte fingerprint (code: `kernel/src/parse.rs:1778-1784`); the section writer refuses a theorem with a body (code: `kernel/src/artifact/decls.rs:211-216`). Measured by Neon over all 9,173 Kernel sections: 467,357 theorems, none with a body. The saving is zero.
- **What is large in the image is indexes and the registry.** On the bundled toolchain image (251 MB raw, 78.8 MB zstd-19, measured by Fable): hint index 37%, name tables and declaration index 6%, section registry 23%, term nodes 25%.
- **The proofs are in Constants**: 62.9% of its raw bytes (artifacts worker, all modules) and about 62% of its compressed bytes (both reviewers), about 271 MB of the archive.
- **Preparing during the download** covers only the native libraries. A 22.5 s serial replay does not hide under a 16 s download, and it keeps the 1.22 GiB peak.
- **The first build derives more than the snapshot and the image**: the `startup/` index caches too (96 MB raw; code: `leap/src/elab/lean_meta/image_index.rs:300-322`). Without them every module's ColdEntries and Ir is scanned.
- **Memory has a second floor.** The peak today is the replay (measured: second 61 of 65). Behind it the build warms a zygote for any build of more than one module (code: `leap/src/build/driver.rs:805-811`), and that process shows 645 MiB anonymous resident at its first module (measured, `prof-cache/run1/leap-build.log`).
- **The 2 s "workspace plan"** is a progress-message timer (code: `leap/src/cli.rs:6119-6122`); the plan was cached in 0.06 s.
- **"Read by the first build" is unreliable.** `touch-run.sh` evicts right after the get wrote the files, without a `sync`, so dirty pages stay resident.
- **A lazy tier cannot fetch per module on first touch.** One `norm_num` build touched Constants in 2,470 artifacts (measured, `touch1/touch-build2.txt`).

### Steps

Every step lands as its own change and is scored with `run-cache.sh --shape user --rounds 2`. Steps 1 to 6 change nothing under `kernel/`.

#### Step 0: measurements and one spike

No product change. Results decide steps 3 to 6.

1. Peak cgroup anonymous memory of a second build, for the benchmark's two-module chain and for a one-module project. The one-module project runs the in-process path today (code: `driver.rs:821-862`), so the difference is what step 3 buys.
2. The real Mathlib image: zstd-19 size per section, plain and with the filters of step 4 (`tools/image_sections.py`, `tools/bootstrap_filter.py`), and which sections begin with the toolchain image's bytes.
3. **Spike:** rebuild the Mathlib image's `HINTS`, `HINT_TABLE` and `DECL_INDEX` from its other sections and compare bytes; the same for the three hash tables.
4. `touch-run.sh` with a `sync` before each evict.
5. Round-trip time to the cache server, and whether it serves range requests over HTTP/2.
6. Why the scored runs take 2 s longer than the profile's get plus build.
7. The first build of a project that imports part of Mathlib, as a baseline for a shape other than the benchmark's.

#### Step 1: streaming get, native libraries during the download

- **Effect:** −5.8 s (hash, decode, untar and verify run under the download; measured tail of `cache-get.log`) and −3.9 s (native libraries; measured, `build.log`). 65.3 → about 55.5 s. Wire and memory unchanged.
- **Changes:** `leap/src/build/dependency_cache.rs` `get`, `fetch` and `unpack` become one pipeline: curl's output through SHA-256 and the zstd decoder into tar, each artifact verified on the pool as it completes (code today: `:92-98`, `:136-164`). `cli.rs` `cache_get` runs `natives` and `custom_targets` beside the download (code: `:4614`, `:5432`).
- **Risks:** none for soundness. An artifact enters the store only after its BLAKE3 matches; index entries and the `downloads/KEY` marker are written only after the archive's SHA-256 matches.

#### Step 2: ship the snapshot, the startup caches and the kernel image

- **Effect:** wire +465 MB (image) +32 MB (snapshot and parser plans) +18 MB (startup caches, estimate) = 1406 MB, +16.1 s. The build drops from 25.2 s to about 2 s. About 48 s. Peak memory: the replay worker and the snapshot maker are gone, leaving the zygote, 0.65–0.75 GiB.
- **Changes:**
  - The packer builds a consumer-shaped workspace (`import Mathlib`) and publishes what that build derived. The archive today holds 9,173 modules; a consumer's set has 9,117 (measured, run logs).
  - `leap cache get` installs the snapshot at `snapshots/<set key>`, the kernel image, section list and manifest at `snapshots/<set key>-image-<version>`, and the startup caches under `startup/`. The image version hashes the kernel ABI and artifact toolchain together. See `driver.rs` (`deps_snapshot_with_progress` and `start_prepare_dependencies`) and `image_index.rs` (`populate`).
  - The parser-plan key takes a symlinked parser export by file identity (code: `leap/src/build/cache.rs:499-510`); it must be by content, or a shipped plan misses on another machine.
  - The snapshot stops recording the producer's artifact path (code: `leap/src/env.rs:2338`).
- **Soundness:**
  - An image is trusted state: the kernel checks its header, bounds and section record on load, not its contents (code: `kernel/src/snapshot.rs:146-160`). The pack manifest carries a digest of the image with what it was made from: the ABI, the toolchain digest, the ordered section list, the module names and the partial-axiom list. Get verifies before sealing the directory.
  - The recorded section order is part of an image's identity and may be a permutation (Astra; code: `driver.rs:1813-1835`), so `sections.bin` ships with it.
  - The proof needs the bytes to be those an earlier run of the same build wrote (Fable and Astra, kernel reviewers). The packer is that run. Byte identity between two homes is not needed.
  - No trust is added: importing a section does no type checking either (code: `kernel/src/artifact/mod.rs:296-336`). The kernel checks the user's modules as today.
- **Other shapes:** a project importing part of Mathlib projects the shipped image (code: `driver.rs:1985-2033`) and makes its snapshot locally, about 2 s.

#### Step 3: in-process build for a chain of modules

- **Effect:** −1 to −2 s. Peak anonymous memory from 0.65–0.75 GiB to an estimated 0.38–0.45 GiB (216 MiB parent, a kernel worker, elaboration). The target is below stock's 0.53 GiB; step 0 confirms or refutes it.
- **Changes:** the single-module path (code: `driver.rs:821-862`) is taken whenever the remaining modules form a chain, building them in order in one process without `compile_dependency_parsers`, `warm_for_multi_lane`, `build_image_caches` and the fork.
- **Risks:** state carried from one module into the next. The test is byte-identical artifacts against the forked path over the regression suites. The kernel still checks each module.

#### Step 4: slim image on the wire

- **Effect:** image 465 → 190–215 MB (estimate, scaled from the toolchain image). −250 to −275 MB, about −8 s. About 39–40 s.
- **Changes:** a transport transform in `leap/`, undone by `leap cache get`:
  - leave out `HINTS`, `HINT_TABLE` and `DECL_INDEX` and rebuild them: 37% of the compressed image. The hash tables too (6%) if the spike reproduces them; they are built from the hashes in index order alone (code: `kernel/src/storage.rs:331-351`).
  - leave out the leading bytes each section shares with the installed toolchain image: about 45 MB.
  - byte-transpose the fixed-width sections and the registry before zstd: term nodes 19.9 → 16.6 MB, registry 17.8 → 13.7 MB (measured by Fable on the toolchain image).
  - The rebuild runs under the download, in partitions, writing into the mapped output: about 2 s of CPU and at most 150 MiB (estimate).
- **Soundness:** get compares a digest of the reassembled image with the producer's before sealing, so what the kernel maps is byte for byte what step 2 ships. A wrong rebuild fails closed.
- **Risks:**
  - The rebuild duplicates kernel layout in `leap/`: the packed node decoding with its side pools, the node fingerprint and the hint key (code: `kernel/src/scope_backend.rs:1233-1264`, `verified_node_eq.rs:10-52`, `hint_index.rs:19-27`). A kernel layout change breaks it. A CI round trip on the toolchain image catches that, and the packer runs the round trip before it publishes.
  - A producer writes the hint index by merging buckets as it extends a base (code: `kernel/src/snapshot/encode.rs:544-663`); the rebuild sorts globally. They should agree and nobody has compared bytes. The step 0 spike does.

#### Step 5: base tier and deferred tier

- **Effect:** the default download drops by 589 MB: proof tails 271, ColdEntries 174, Kernel sections 144. Transposing the Constants nodes saves about 33 MB more (measured by Fable: 0.80x on the non-proof part). Base: headers 6, Entries 68, non-proof Constants 134, Ir 45, Module and Records 17, snapshot and parser plans 32, startup caches 18, image 190–215 = **510–535 MB**, 16–17 s of link. About 19–21 s.
- **Changes:**
  - **Transport:** a manifest, a base stream grouped by section kind, and a deferred pack grouped by section kind and fetched by range. The manifest commits, per module, the artifact ID, each section's length and BLAKE3, and the proof-tail cut with a BLAKE3 of each side. The artifact format does not change.
  - **Store:** a partial store beside the canonical one, holding immutable, verified per-section files. Nothing partial is ever at the canonical path. A complete artifact is promoted by full verification and rename.
  - **Readers:** one "ensure this section" call before a proof node, a cold region or a kernel section is used. `MappedModule::deferred` is the hook for proofs (code: `leap/src/env.rs:797-815`). Dependencies' ColdEntries and Ir are mapped on first use, not at startup (code today: `lean_meta.rs:5504-5545`).
  - **Fetch:** in clusters of neighbouring modules, never one module per round trip. `leap cache get --full` downloads everything.
- **What stays in the base, and why:**
  - Ir: an ordinary build reads it. The benchmark build itself runs Mathlib's header linter from its IR (measured: its warnings in `A11/build.out`).
  - Module and Records: a project importing part of Mathlib reads them for every module of its set to make its snapshot (code: `driver.rs:1700`, `leap/src/build/deps.rs:495-498`).
- **What a build can need from the deferred tier:**
  - Proof tails: Lean code that reads a theorem's value, the fallback of `#print axioms`, and adopting a duplicate theorem (code: `elab/lean_meta/lazy_value.rs`, `elab/lean_meta/env.rs:9616`, `meta/visible.rs:383`). Rare.
  - ColdEntries: the compiler's LCNF data, docstrings and declaration ranges (code: `elab/lean_meta/env.rs:358-371`). The benchmark reads none. A project that compiles a `def` calling imported functions, or uses `to_additive`, does.
  - Kernel sections: only a set the shipped image neither covers nor prefixes, which replays. Then all of them, as one range.
- **Soundness:** nothing the kernel reads is deferred while the image is used: it holds every type and definition value, and the kernel never reads a theorem's value. The kernel checks a section's hash itself when it imports one (code: `kernel/src/artifact/mod.rs:303`).
- **Risks:** a real project's first build fetches from the network during the build, and fails offline without `--full`. That is a behaviour difference from stock and a decision for Gregor (section 4).
- **Landing:** in two parts. First the partial store with Kernel sections and proof tails deferred, which no ordinary build touches. Then ColdEntries with deferred mapping and cluster fetch. Tests: `#print`, `#print axioms`, a compiled `def`, `to_additive`, the language server's hover, and a build with the network off.

#### Step 6 (gated): hot set and clustered fetch for Constants

- **Effect:** the `norm_num` build touched 18% of Constants by pages (measured). Shipping a recorded hot set and fetching the rest in clusters takes roughly 75–95 MB off: 415–460 MB in total, about 16–18 s. Ir joins if step 5's measurements show builds read little of it.
- **Changes:** the packer records which parts a canonical consumer build reads, with the mechanism of `leap/src/build/startup_files.rs`. The base carries those. The rest is packed in superblocks of neighbouring modules, fetched on a miss with prefetch along the import order.
- **Gate:** a prototype with simulated round-trip times and a real project, and Gregor's decision on offline builds. This is the step most shaped by the benchmark; a real project touches more.

#### Step K: registry trim, a kernel train

- The image's registry stores row maps for names, levels and terms per module, though a section refers to another module's rows only for declarations (Neon; code: `kernel/src/artifact/arena.rs:100-134`, `kernel/src/artifact/io/bootstrap.rs:66-71`). Dropping the unused maps would save an estimated 60–90 MB on the wire.
- It is the kernel team's to decide and do. Nothing above depends on it.

### Answers

- **Does anything read an imported theorem's value?** The kernel: no. The elaborator: only on the paths listed under step 5, all through `Env::thm_value` (code: `leap/src/env.rs:1461`). The other callers handle the module being built.
- **Are the image and the snapshot machine-independent?** For one binary, yes in function: the release already ships both for the toolchain (code: `leap/src/build/cache.rs:150-164`). Not byte-identical between homes: the snapshot has a clock stamp and a path, and the image depends on the recorded order. Shipping needs neither.
- **Theorem-value share:** Kernel sections 0%. Constants 62.9% raw, about 271 MB compressed.
- **Range requests on a first build:** none on the benchmark after step 5. Real projects fetch ColdEntries clusters; how many is to be measured.
- **Peak memory:** the replay today; then the zygote; after step 3 an estimated 0.38–0.45 GiB, unmeasured.

### Open questions

**Gregor**

1. After step 5 a real project's build may fetch from the cache server, and a build without network can fail unless the user ran `leap cache get --full`. Is that acceptable as the default? An alternative: `leap cache get` returns once the base is in and keeps downloading the deferred tier in the background.
2. Is about 1.4 times faster than stock (steps 1 to 5), and up to 2 times with step 6 and K, the target? More needs a faster link or a kernel that loads its environment on demand.

**Kernel coordinator and reviewers**

1. Step 4 keeps the index rebuild in `leap/`, checked by a digest of the whole image. Would you rather expose a `pub` rebuild in `kernel/`?
2. Is a digest of the reassembled image, compared with the producing run's, enough for the provenance premise?
3. Step K: does any path need the registry's name, level and term row maps of other modules?
4. The full list of inputs an image's bytes depend on, for the manifest.
5. Is an extended image's append-only data prefixed byte for byte by its base's?

**Artifacts worker**

1. Is the partial store (immutable per-section files, pack-level commitments, no format change) acceptable? The Constants reader indexes nodes over one contiguous slice (code: `leap/src/build/const_section.rs:978`), so two files need two slices or adjacent mappings.
2. Which readers assume a whole `.oleap` at the canonical path?
3. Do you want reproducible packs? Then the snapshot's stamp and map orders need fixing; shipping does not need it.
4. `startup/region-headers.bin` is one file for all sets. How should get install a pack's entries?
5. What are the 56 archive modules outside a consumer's set?

**Mathlib worker**

1. The step 0 measurements.
2. Which set shapes miss the shipped image entirely and replay, for example Mathlib plus another dependency package?
3. Server limits on concurrent range requests.
