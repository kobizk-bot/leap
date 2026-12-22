# Agents

Notes for coding agents, and people, working on leap. [CONTRIBUTING.md](CONTRIBUTING.md) covers pull requests and their checks. [POLICIES.md](POLICIES.md) covers versions, branches and compatibility with Lean.

## Build

leap runs on Linux x86-64 with AVX2. It also builds from source and runs on Linux aarch64, on a kernel with 4 KiB pages and with lld (`ld.lld`) installed; releases and the binary cache are x86-64 only. The Rust toolchain is pinned in `leap/rust-toolchain.toml` (rustup picks it up), and the Lean toolchain in `leap/lean-meta/lean-toolchain` (elan picks it up).

```sh
cd leap
cargo build --release                       # leap-elab, the elaborator, CLI and language server
(cd lean-meta && lake build)                # the Lean meta layer leap-elab runs
./native.sh target/release/leap-elab        # its native library
```

Build on a machine with enough cores and memory: a release build of `leap-elab` takes several minutes, and many tests build Lean projects.

## Test

- Unit tests: `cargo test --release --lib --bins` in `leap/` and in `leap/lean-rt/`, `cargo test --release --locked` in `kernel/` (`bench/gate/unit-tests.sh` runs them).
- A feature's fixture against stock Lean: the `leap/*-regress.sh` scripts.
- Lean's own test suite: `bench/lean-tests/run.py`.
- A failed CI item again, as the CI ran it: the `bench/gate/rerun.sh` command the failing check names.

The CI's jobs (`bench/ci/job.sh`) also build Lean core and project modules over prebuilt dependency data that only the CI's machines have. Test what you changed locally, and leave the full runs to the CI.

## Conventions

- Match stock Lean's observable behaviour: results, errors and messages, names and types. How leap computes them is its own.
- Port a Lean component whole, from Lean's source: every branch, option and error path. No special cases that only make one test pass.
- Keep `main` merged into your branch: merge, never rebase or force-push.
- A change that undoes a file's later change on `main` needs a `Reverts: COMMIT` trailer naming that commit, or the revert check stops it.
- `unsafe` Rust and heartbeat accounting are ratcheted: a change that adds `unsafe` sites beyond a file's row in `bench/gate/unsafe-budget.tsv`, or heartbeat sites outside `bench/gate/heartbeats.tsv`, fails its checks. Use the typed object layer instead of raw objects: `Obj` and `Ref` (`leap/lean-rt/src/obj.rs`) and the `prim!` macro (`leap/lean-rt/src/typed.rs`).
- Each push to an open pull request runs the checks on paid machines: push work you have finished and tested.

zkSecurity's own agents follow the rules in zksecurity/leap-internal's `agents/WORKER-RULES.md`.
