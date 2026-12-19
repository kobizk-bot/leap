---
name: leap
description: Install, run, configure, upgrade, and troubleshoot the Leap Lean 4 toolchain (`leap` CLI, toolchains, caches, editor/LSP setup, and compatibility with Lake and stock Lean). Use when building or checking Lean projects with Leap, setting up VS Code or `elan` with Leap, passing CLI or `-D` flags, debugging Leap caches or toolchains, or checking Leap's platform support and differences from stock Lean.
---

# Leap Toolchain Reference

Leap is a Lean 4 toolchain written in Rust with an independent type-checking kernel (`leap-kernel`), native parser, elaborator, metaprogramming runtime (`lean-rt`), Lake-compatible build driver, and language server. Keep a project's existing `lean-toolchain` file unchanged; Leap reads `lean-toolchain`, `lakefile.lean`/`lakefile.toml`, and `lake-manifest.json` directly and downloads the matching published toolchain on first use.

## Platform and Prerequisites

- **Supported platform:** Linux x86-64 with AVX2 (`x86-64-v3`). macOS and other non-Linux platforms are not supported yet.
- **Required host tools:** `curl`, `tar`, `sha256sum`, `git`, a C compiler (`cc`), `nm`, and `flock`. Lean, `elan`, and Rust do not need to be installed.
- **Supported Lean versions:** Check [published Lean versions](https://github.com/zksecurity/leap/blob/main/release/versions.txt) (Lean 4.35 and 4.36) and [the release list](https://github.com/zksecurity/leap/releases).

## Installation, Upgrades, Toolchains, and Caches

Install the latest release under `~/.leap` (verifying its SHA-256 checksum):

```sh
curl -fsSL https://raw.githubusercontent.com/zksecurity/leap/main/install.sh | sh
```

Pin a specific release tag from the release list:

```sh
curl -fsSL https://raw.githubusercontent.com/zksecurity/leap/main/install.sh | sh -s -- <TAG>
```

Open a new terminal or add `~/.leap/bin` to `PATH` in Bash/Zsh:

```sh
export PATH="$HOME/.leap/bin:$PATH"
```

Toolchain, update, and cache commands:

- `leap update` (alias `leap self-update`): installs the newest release for each installed Lean version and for the latest release's Lean version, reporting each change. Flags: `--check` (check without installing), `--prune` (remove older releases from `~/.leap/toolchains`), or `leap update <TAG>` (install a specific release).
- `leap toolchain list|install <VERSION>|remove <VERSION>`: lists installed and published toolchains, installs a toolchain for a Lean version (for example `leap toolchain install 4.36.0`), or removes one.
- `leap cache get`: fetches Leap's prebuilt dependency cache for the workspace (in Mathlib projects, use `leap cache get` for Leap's cache, while `leap exe cache get` and `lake exe cache get` run Mathlib's own cache executable for stock `.olean` files). Leap imports cached modules and loads cached kernel images without checking their declarations again locally, so using the cache trusts the cache host (see [kernel assumptions](https://github.com/zksecurity/leap/blob/main/kernel/verification/ASSUMPTIONS.md#multi-process-builds)).
- `leap cache status` / `leap cache clean`: inspects or clears cached build data under `~/.cache/leap` while keeping installed toolchains.
- Each release records its artifact format in `metadata.json` beside its tarball; artifacts built under a different format rebuild automatically on first use.
- **Uninstall:** remove `~/.leap`, `~/.cache/leap`, and the `PATH` line added to your shell profile.

## CLI Reference

Run `leap` in place of `lake` from any directory containing `lakefile.lean` or `lakefile.toml`:

- `leap build [TARGET…]`: builds default targets or named libraries, executables, modules, facets, custom Lake targets, or `.lean` files. Reuses cached downloads under `~/.cache/leap`, automatically fetches Leap's prebuilt dependency cache when the dependency set is not complete locally (unless `--no-cache` or `--offline` is passed), converts up-to-date stock `.olean` files, and elaborates remaining modules from source. Exits with status 1 if any module fails.
  - `--no-cache` / `--offline`: skip remote dependency cache downloads.
  - `--no-olean`: ignore stock `.olean` files and cached results that depend on them.
  - `--wfail`: fail on warnings, including cached warnings replayed from imported dependencies.
  - `-j N`: cap concurrent workers (for example `leap -j 2 build` on memory-constrained machines).
- `leap exe NAME [ARG…]`: builds executable `NAME` and runs it with the given arguments.
- `leap lean [OPTIONS] FILE`: builds a workspace module or standalone `.lean` file and prints its diagnostics. Applies `-D` flags for the requested file in order: `moreLeanArgs` first, then CLI flags, then `leanOptions` (later values win; scoped `set_option` overrides). Scratch files outside declared libraries use root package settings. Matching Lake, `weakLeanArgs` applies to builds and imported dependencies but is skipped for the requested file. Replays cached warnings from imported dependencies (`--wfail` fails on them).
  - Example strict single-file check: `leap lean -DmaxHeartbeats=20000 -DwarningAsError=true File.lean` (imported modules keep their own build settings; for a project-wide policy, set both options in the lakefile's `leanOptions` and run `leap build`).
- `leap env lean [OPTIONS] FILE`: runs `lean` with Lean's defaults plus explicit CLI flags even when the lakefile sets the same options, keeping imported modules' Lake settings. Emits only the file's own diagnostics (skipping cached dependency warnings) with stock-compatible stdout and stderr.
- `leap -d DIR …`: runs the command in project directory `DIR`.

**New Mathlib projects:** `lake new NAME math` tracks Mathlib's `master`, which may target a Lean version newer than the published Leap toolchains. Pin Mathlib in `lakefile.toml`'s `[[require]]` entry to a supported release and run `lake update`:

- Lean 4.36.0 (`leanprover/lean4:v4.36.0`): `rev = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"`
- Lean 4.35.0 (`leanprover/lean4:v4.35.0`): `rev = "56a005855ea17e0b0958f73ec801ae140b0a1679"`

## Language Server and Editor Setup

Leap ships `lean` and `lake` entry points and a Lean 4 language server compatible with the standard VS Code extension (`leanprover.lean4` / `vscode-lean4`) and other LSP clients, supporting diagnostics, progress reporting, Infoview goals and widgets, hover, go-to-definition (including Lean core sources), completions, symbols, references, rename, and incremental re-elaboration.

1. Link Leap as an `elan` toolchain (`install.sh` does this automatically when `elan` is already installed):

   ```sh
   elan toolchain link leap ~/.leap/front
   ```

2. Build the project once so Leap's module artifacts for imports are ready:

   ```sh
   leap build
   ```

3. Switch the project to the `leap` toolchain without editing `lean-toolchain`:

   ```sh
   elan override set leap
   ```

4. Open the project in VS Code (if already open, run **Lean 4: Restart Server**).

To switch a project back to stock Lean, run `elan override unset` and restart the language server. Because `elan` links `leap` to `~/.leap/front`, upgrade Leap with `leap update` rather than `elan update`, then restart the server.

## Compatibility and Known Differences

- **Supported projects and features:** Lake projects (`lakefile.lean` and `lakefile.toml`), Lean core with compiled IR, Mathlib, verification libraries (CompPoly, CompStark, Aeneas, Clean, Veil), precompiled modules, `extern_lib`, `moreLinkObjs`, and native executables.
- **Kernel checking and stock `.olean` interoperability:** Local `leap-kernel` checks run on the new declarations of modules elaborated from source, converted from stock `.olean` files (such as those fetched by `lake exe cache get`), or repacked from a cached module for a different set of imports on this machine (a declaration already present in an import can be adopted from that import). If conversion declines a module, Leap builds it from source. Direct imports of cached kernel sections and loads of cached or release-bundled kernel images (whether fetched by `leap cache get`, fetched automatically by `leap build`, reused from `~/.cache/leap`, or shipped with the release) skip local re-checking. Leap stores its compiled Lake config under `.lake/leap/config`, leaving `.lake/config` intact for stock Lake. Leap writes `.oleap` artifacts rather than `.olean` files, so stock Lean and Lake do not consume Leap's build outputs.
- **Prebuilt dependency caches:** Published for Mathlib v4.36.0 (`fc4f59e577`) and v4.35.0 (`56a005855e`) and their dependencies. Projects on other Mathlib revisions convert stock `.olean` files when present or build from source on first use.
- **Known differences from stock Lean:**
  - A proof can time out in `leap-kernel` at the same heartbeat limit as stock Lean when comparing applications of the same function with repeated arguments. Check the unchanged file with stock Lean before raising the limit.
  - If a metaprogram catches a type mismatch after a declaration check has used part of its heartbeat budget, Leap can give recovery a fresh budget and install a named axiom where stock leaves the name unavailable. Use `#print axioms MyTheorem` to inspect dependencies.
  - Leap rejects conflicting definitions of the same name even when one enters through a private import.
  - Diagnostic wording and warning counts can differ slightly from stock Lean.
- **Not yet supported:** macOS and other non-Linux platforms, Lean versions outside the published list, and general Lake subcommands such as `lake script` (use stock `lake` for scripts).

## Measuring and Troubleshooting

- **Measuring edit cycles:** The first build can spend most of its time downloading, converting, or compiling dependencies and preparing local caches. To measure incremental builds, run `leap build` once with no changes, edit a proof, and repeat with matching targets, CPU allocation, and dependency setup.
- **`leap: command not found`:** Open a new terminal, export `~/.leap/bin` on `PATH`, or check the installation with `"$HOME/.leap/bin/leap" toolchain list`.
- **No release for your Lean version:** Compare `cat lean-toolchain` with [published Lean versions](https://github.com/zksecurity/leap/blob/main/release/versions.txt). If listed, install it with `leap toolchain install <VERSION>`; otherwise use stock Lean for that project.
- **Out of memory during parallel builds:** Pass `-j` to limit concurrent workers (for example `leap -j 2 build`). A single very large module can still exceed available memory.
