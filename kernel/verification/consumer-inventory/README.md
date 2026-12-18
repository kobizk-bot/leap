# Release consumer inventories

The elaborator, kernel worker, and CLI all live in the same `leap-elab` executable. Release wrappers select `leap`, `lean`, and `lake` via `argv[0]`, while packaged programs start in `leap-launch` and re-execute the payload runtime in `run-program` mode.

Each release directory under `releases/<tag>/` records two logical inventories (`cli.json` and `elaborator-worker.json`), a build record (`release.json`), and a checksum for the archived compiler data.

## Reading and verifying the data

Unpack the published release into `dist` and its compiler-inventory archive into `data`, then verify the archive digest and deployed executables using the `check-data.py` matching that release record's schema. With `tools`, `record`, and `archives` set to absolute paths for this directory, `releases/<tag>`, and the directory holding `$TAG-compiler-inventory.tar.zst`:

```bash
(cd "$archives" && sha256sum -c "$record/archive.sha256")
mkdir data
tar -I zstd -xf "$archives/$TAG-compiler-inventory.tar.zst" -C data
python3 "$tools/check-data.py" "$record" data dist/bin
```

| File | Contents |
| --- | --- |
| `summary/leap-elab/sites.json` | Typed source sites (site numbers are local to the archived capture), monomorphic MIR boundaries, kernel callbacks with argument types/spans, dispatchers, forks, signals, and extern registrations |
| `indirect.jsonl` | Possible target candidates carrying compilation target and local instance ID across the captured crate set (matched by signature or vtable); empty lists mark sites with no captured Rust candidate |
| `capture/*/mono.tsv` | Raw monomorphic instances, sources, and call edges |
| `native/native.json` | Index of release native libraries (`leap_native_index`); per-library JSONL records module/function indices, offsets, arities, direct/adapter virtual addresses (verified against executable load segments), and optional name addresses |

How the mode walk summarizes reachability:

- **Per-mode reachability:** Follows same-address-space MIR references from each mode's root (including inlined code, local address-taking, and local vtables) without merging cross-process re-exec targets or whole-binary indirect candidates from other modes.
- **Cross-process handoffs:** Re-exec targets identified by literal process arguments are recorded separately in `modeSummary[mode].processHandoffs` and `processHandoffModes`.
- **Unresolved indirect sites:** `modeSummary` reports per-mode `reachedNodes`, `indirectSites`, and same-address-space `withoutCandidates`. Each manifest's `unresolvedByMode` records the `withoutCandidates` count per selected mode, and `otherCompiledOperations` lists operations with no reference from any of the manifest's selected roots.
- **Runtime native libraries:** Native libraries supplied by a workspace at runtime carry their own descriptors outside `native/native.json`.

## Reproducing the capture

Run from the release checkout using its original build path, Cargo profile, toolchain, and environment. Perform a clean, unwrapped Cargo build with `-v` and keep its target directory. Avoid installing extra `rust-src` (which can alter embedded source locations) or setting `RUSTC_WRAPPER` (which changes embedded build IDs).

The observer links against private compiler libraries from the matching `rustc-dev` component. Run these commands after the normal link:

```bash
bash "$tools/build-observer.sh" "$work/observe"
python3 "$tools/replay.py" "$checkout/leap" "$work/cargo-build.log" "$dist/bin" "$work/capture" "$work/observe"
python3 "$tools/summarize.py" "$work/capture" "$work/summary"
python3 "$tools/native.py" "$dist/bin/native" "$dist/bin" "$work/native"
```

The replay verifies both executable digests, recovers compiler arguments and build-script settings from Cargo's verbose log and dependency files, and captures typed bodies, monomorphic instances, and references for the binary, client library, launcher, runtime, and kernel before codegen.

Reproducing a capture requires a byte-identical build of `leap-elab` and `leap-launch` matching `release.json`. Any indirect call site with an empty candidate list (such as a dynamically loaded native adapter or an uninstantiated callback) must be assessed separately, alongside the meta extern table and the exported `leap_call_export` runtime dispatch symbol.

`check-data.py` checks data identity and internal consistency only. A production soundness claim also requires a matching extracted kernel image and a reviewed interpretation covering every inventoried operation.
