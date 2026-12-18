# Release consumer inventories

The elaborator, kernel worker and CLI run in the same `leap-elab` executable. The release wrappers select `leap`, `lean` and `lake` by argv[0]. A packaged program starts in `leap-launch` and re-executes the payload's runtime in `run-program` mode. Each release directory contains two logical inventories, a build record and a digest of the underlying compiler data.

## Read the data

Unpack the published release into `dist` and its compressed compiler-inventory archive into `data`. Verify the archive checksum and check both deployed executables with the `check-data.py` matching that release record's schema. Captures produced by this `summarize.py` include `modeSummary`, `processHandoffModes`, and `unresolvedByMode`, and are checked with this `check-data.py`. With `tools`, `record`, and `archives` set to absolute paths for this inventory directory, the matching release record (`releases/<tag>`), and the directory holding `$TAG-compiler-inventory.tar.zst`, run

```bash
(cd "$archives" && sha256sum -c "$record/archive.sha256")
mkdir data
tar -I zstd -xf "$archives/$TAG-compiler-inventory.tar.zst" -C data
python3 "$tools/check-data.py" "$record" data dist/bin
```

Each operation in a manifest names a rustc definition. Its site numbers index the typed source sites and monomorphic MIR boundary rows in `summary/leap-elab/sites.json`. These include inferred methods, value accessors, formatting and drop glue. Kernel callbacks retain the types and spans of their arguments. The dictionary also records dispatcher arms, process arguments, forks, signal sites and registrations from the meta host's extern table. `otherCompiledOperations` retains definitions for which that mode has no reference in the collected graph.

The mode walk follows same-address-space MIR references from each mode's root, including inlined code, local address-taking and local vtable entries, without merging cross-process re-exec targets or whole-binary indirect candidates from other modes. Re-exec targets identified by literal process arguments are recorded separately in `modeSummary[mode].processHandoffs` and in each consumer manifest's `processHandoffModes`. `modeSummary` also reports per-mode `reachedNodes`, `indirectSites` and same-address-space `withoutCandidates` (matching addresses and vtables instantiated by nodes reached in that mode or in other captured crates), and each manifest mirrors those per-mode counts in `unresolvedByMode`. Candidates in `indirect.jsonl` carry the compilation target and local instance ID across the whole captured crate set. A signature or vtable match identifies possible targets, and empty lists record sites where the compiler data supplies none. Raw `capture/*/mono.tsv` contains the instance, source and edge data.

`native/native.json` indexes the libraries supplied by the release. Each per-library JSONL groups its function records by descriptor. A function row gives the module and function indices, declaration offset, arity, direct and adapter virtual addresses and optional name address. The reader reads `leap_native_index`, follows the self-relative offsets to module descriptors and function records, and checks every direct and adapter address against an executable load segment. Native libraries supplied by a workspace at runtime have their own descriptors.

## Reproduce the capture

Use the release checkout, its original build path, Cargo profile, toolchain and environment. Capture a clean, unwrapped normal Cargo build with `-v` and keep its target directory. The observer uses the compiler's private libraries from the matching `rustc-dev` component. Installing `rust-src` can alter embedded source locations. Setting `RUSTC_WRAPPER` also changes the build IDs embedded by the elaborator. The commands below run the observer after the normal link.

```bash
bash "$tools/build-observer.sh" "$work/observe"
python3 "$tools/replay.py" "$checkout/leap" "$work/cargo-build.log" "$dist/bin" "$work/capture" "$work/observe"
python3 "$tools/summarize.py" "$work/capture" "$work/summary"
python3 "$tools/native.py" "$dist/bin/native" "$dist/bin" "$work/native"
```

The replay checks both executable digests and reads the compiler argv from Cargo's verbose output. It recovers build-script settings from the normal build, checks them against rustc's dependency files, captures the binary, client library, launcher, runtime and kernel compilations, and stops before code generation. Each target directory includes its argv, effective target configuration, typed bodies and calls, monomorphic instances and references. The site numbers are local to the archived capture.

A capture requires a byte-identical reproduction of the deployed `leap-elab` and `leap-launch` binaries, using the source path, toolchain, and build metadata recorded in `release.json`. Any indirect call site without a Rust target candidate in the captured crates (such as a native adapter call loaded from a module descriptor, or a callback whose producer has no monomorphic instance in the binary) remains in the data with an empty candidate list and must be assessed separately, alongside the meta extern table and the exported `leap_call_export` runtime dispatch symbol.

`check-data.py` checks the identity and internal consistency of this data. A production soundness claim also requires the matching extracted kernel image and a reviewed interpretation covering every inventoried operation.
